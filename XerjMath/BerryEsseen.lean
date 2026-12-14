/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Berry-Esseen Theorem

This file formalizes the Berry-Esseen theorem on the rate of convergence in the Central Limit
Theorem:
1. (`norm_charFun_sub_quadratic`) Third-order Taylor bound for characteristic functions of
   mean-zero random variables with finite third absolute moment.
2. (`esseen_smoothing`) Esseen's smoothing inequality bounding `|cdf μ x - cdf ν x|` in terms
   of the truncated `L^1` distance `(1/|t|) ‖charFun μ t - charFun ν t‖` and the Lipschitz
   constant of `cdf ν`.
3. (`berry_esseen`) There exists a universal constant `C > 0` such that for any i.i.d.
   mean-zero real random variables `X_0, X_1, ...` with `E[X_0^2] = σ^2 > 0` and
   `ρ = E[|X_0|^3] < ∞`, and any `n ≥ 1` and `x ∈ ℝ`,
   `|P((σ √n)⁻¹ ∑_{k<n} X_k ≤ x) - Φ(x)| ≤ C * ρ / (σ^3 √n)`.
-/

namespace BerryEsseen

open MeasureTheory ProbabilityTheory Complex Filter
open scoped Real Topology FourierTransform NNReal

/-! ### Section 1: Characteristic function Taylor bounds -/

private lemma hasDerivAt_exp_mul_I (u : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I))
      (Complex.I * Complex.exp (u * Complex.I)) u := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) (1 * Complex.I) u :=
    (Complex.ofRealCLM.hasDerivAt).mul_const Complex.I
  simpa [one_mul, mul_comm] using h1.cexp

private lemma norm_exp_mul_I_sub_one (u : ℝ) :
    ‖Complex.exp (u * Complex.I) - 1‖ ≤ |u| := by
  have h_int : Complex.exp (u * Complex.I) - 1 =
      ∫ s in (0 : ℝ)..u, Complex.I * Complex.exp (s * Complex.I) := by
    have h_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) u,
        HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I))
          (Complex.I * Complex.exp (s * Complex.I)) s := fun s _ => hasDerivAt_exp_mul_I s
    have h_cont : Continuous (fun s : ℝ => Complex.I * Complex.exp (s * Complex.I)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv (h_cont.intervalIntegrable 0 u)]
    simp
  rw [h_int]
  have h_le : ∀ s ∈ Set.uIoc (0 : ℝ) u, ‖Complex.I * Complex.exp (s * Complex.I)‖ ≤ 1 := by
    intro s _
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
  calc ‖∫ s in (0 : ℝ)..u, Complex.I * Complex.exp (s * Complex.I)‖
    _ ≤ 1 * |u - 0| := intervalIntegral.norm_integral_le_of_norm_le_const h_le
    _ = |u| := by simp

private lemma norm_exp_mul_I_sub_linear (u : ℝ) :
    ‖Complex.exp (u * Complex.I) - (1 + u * Complex.I)‖ ≤ u ^ 2 / 2 := by
  have h_int : Complex.exp (u * Complex.I) - (1 + u * Complex.I) =
      ∫ s in (0 : ℝ)..u, Complex.I * (Complex.exp (s * Complex.I) - 1) := by
    have h_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) u,
        HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I) - (1 + s * Complex.I))
          (Complex.I * (Complex.exp (s * Complex.I) - 1)) s := by
      intro s _
      have h1 := hasDerivAt_exp_mul_I s
      have h2 : HasDerivAt (fun s : ℝ => 1 + (s : ℂ) * Complex.I) Complex.I s := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I).const_add (1 : ℂ)
      convert h1.sub h2 using 1
      ring
    have h_cont : Continuous (fun s : ℝ => Complex.I * (Complex.exp (s * Complex.I) - 1)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv (h_cont.intervalIntegrable 0 u)]
    simp
  rw [h_int]
  have h_le : ∀ s ∈ Set.uIoc (0 : ℝ) u, ‖Complex.I * (Complex.exp (s * Complex.I) - 1)‖ ≤ |s| := by
    intro s _
    rw [norm_mul, Complex.norm_I, one_mul]
    exact norm_exp_mul_I_sub_one s
  have h_int_abs : abs (∫ s in (0 : ℝ)..u, |s|) = u ^ 2 / 2 := by
    rcases le_or_gt 0 u with hu | hu
    · have h_eq : ∫ s in (0 : ℝ)..u, |s| = ∫ s in (0 : ℝ)..u, s :=
        intervalIntegral.integral_congr fun s hs => by
          rw [Set.uIcc_of_le hu] at hs; exact abs_of_nonneg hs.1
      rw [h_eq, integral_id]
      simp [abs_of_nonneg (by positivity : 0 ≤ u ^ 2 / 2)]
    · have h_eq : ∫ s in (0 : ℝ)..u, |s| = ∫ s in (0 : ℝ)..u, (-s) :=
        intervalIntegral.integral_congr fun s hs => by
          rw [Set.uIcc_of_ge hu.le] at hs; exact abs_of_nonpos hs.2
      rw [h_eq, intervalIntegral.integral_neg, integral_id]
      simp [abs_of_nonneg (by positivity : 0 ≤ u ^ 2 / 2)]
  calc ‖∫ s in (0 : ℝ)..u, Complex.I * (Complex.exp (s * Complex.I) - 1)‖
    _ ≤ abs (∫ s in (0 : ℝ)..u, |s|) := by
        rcases le_or_gt 0 u with hu | hu
        · refine (intervalIntegral.norm_integral_le_of_norm_le hu
            (ae_of_all _ fun s _ => by rw [norm_mul, Complex.norm_I, one_mul]; exact norm_exp_mul_I_sub_one s)
            (continuous_abs.intervalIntegrable 0 u)).trans (le_abs_self _)
        · rw [intervalIntegral.integral_symm, norm_neg, intervalIntegral.integral_symm u 0, abs_neg]
          refine (intervalIntegral.norm_integral_le_of_norm_le hu.le
            (ae_of_all _ fun s _ => by rw [norm_mul, Complex.norm_I, one_mul]; exact norm_exp_mul_I_sub_one s)
            (continuous_abs.intervalIntegrable u 0)).trans (le_abs_self _)
    _ = u ^ 2 / 2 := h_int_abs

private lemma norm_exp_mul_I_sub_quadratic (u : ℝ) :
    ‖Complex.exp (u * Complex.I) - (1 + u * Complex.I - (u : ℂ) ^ 2 / 2)‖ ≤ |u| ^ 3 / 6 := by
  have h_int : Complex.exp (u * Complex.I) - (1 + u * Complex.I - (u : ℂ) ^ 2 / 2) =
      ∫ s in (0 : ℝ)..u, Complex.I * (Complex.exp (s * Complex.I) - (1 + s * Complex.I)) := by
    have h_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) u,
        HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I) - (1 + s * Complex.I - (s : ℂ) ^ 2 / 2))
          (Complex.I * (Complex.exp (s * Complex.I) - (1 + s * Complex.I))) s := by
      intro s _
      have h1 := hasDerivAt_exp_mul_I s
      have h2 : HasDerivAt (fun s : ℝ => 1 + (s : ℂ) * Complex.I - (s : ℂ) ^ 2 / 2)
          (Complex.I - s) s := by
        have h_sq : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 2 / 2) (s : ℂ) s := by
          simpa using ((Complex.ofRealCLM.hasDerivAt.pow 2).div_const 2)
        have h_lin : HasDerivAt (fun s : ℝ => 1 + (s : ℂ) * Complex.I) Complex.I s := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I).const_add (1 : ℂ)
        exact h_lin.sub h_sq
      convert h1.sub h2 using 1
      rw [mul_sub, mul_add, mul_one, ← mul_assoc, mul_comm Complex.I (s : ℂ), mul_assoc,
        Complex.I_mul_I]; ring
    have h_cont : Continuous (fun s : ℝ => Complex.I * (Complex.exp (s * Complex.I) - (1 + s * Complex.I))) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv (h_cont.intervalIntegrable 0 u)]
    simp
  rw [h_int]
  have h_le : ∀ s ∈ Set.uIoc (0 : ℝ) u,
      ‖Complex.I * (Complex.exp (s * Complex.I) - (1 + s * Complex.I))‖ ≤ s ^ 2 / 2 := by
    intro s _
    rw [norm_mul, Complex.norm_I, one_mul]
    exact norm_exp_mul_I_sub_linear s
  have h_int_sq : abs (∫ s in (0 : ℝ)..u, s ^ 2 / 2) = |u| ^ 3 / 6 := by
    rw [intervalIntegral.integral_div, integral_pow]
    norm_num
    rw [abs_div, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  calc ‖∫ s in (0 : ℝ)..u, Complex.I * (Complex.exp (s * Complex.I) - (1 + s * Complex.I))‖
    _ ≤ abs (∫ s in (0 : ℝ)..u, s ^ 2 / 2) := by
        rcases le_or_gt 0 u with hu | hu
        · refine (intervalIntegral.norm_integral_le_of_norm_le hu
            (ae_of_all _ fun s _ => by rw [norm_mul, Complex.norm_I, one_mul]; exact norm_exp_mul_I_sub_linear s)
            (((continuous_pow 2).div_const 2).intervalIntegrable 0 u)).trans (le_abs_self _)
        · rw [intervalIntegral.integral_symm, norm_neg, intervalIntegral.integral_symm u 0, abs_neg]
          refine (intervalIntegral.norm_integral_le_of_norm_le hu.le
            (ae_of_all _ fun s _ => by rw [norm_mul, Complex.norm_I, one_mul]; exact norm_exp_mul_I_sub_linear s)
            (((continuous_pow 2).div_const 2).intervalIntegrable u 0)).trans (le_abs_self _)
    _ = |u| ^ 3 / 6 := h_int_sq

/-- Third-order Taylor bound for the characteristic function of a mean-zero probability measure
on `ℝ` with finite third absolute moment. -/
theorem norm_charFun_sub_quadratic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {σ : ℝ} (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = σ ^ 2)
    (h3 : Integrable (fun x : ℝ => |x| ^ 3) μ) (t : ℝ) :
    ‖charFun μ t - (1 - (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)‖ ≤
      (∫ x : ℝ, |x| ^ 3 ∂μ) * |t| ^ 3 / 6 := by
  have h1 : Integrable (fun x : ℝ => |x|) μ := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add h3)
      (continuous_abs.measurable.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg x)]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|x| - 1), mul_nonneg (sq_nonneg |x|) (abs_nonneg x)]
  have h1' : Integrable (fun x : ℝ => x) μ :=
    Integrable.mono' h1 (by fun_prop) (ae_of_all _ fun x => by simp)
  have h2 : Integrable (fun x : ℝ => x ^ 2) μ := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add h3)
      ((continuous_pow 2).measurable.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
    dsimp only [Pi.add_apply]
    have h_abs_sq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    nlinarith [sq_nonneg (|x| - 1), abs_nonneg x]
  have h_exp_int : Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
    rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.norm_exp_ofReal_mul_I]
  have h_poly_int : Integrable (fun x : ℝ => (1 : ℂ) + (t : ℂ) * (x : ℂ) * Complex.I -
      ((t : ℂ) * (x : ℂ)) ^ 2 / 2) μ := by
    refine ((integrable_const (1 : ℂ)).add ?_).sub ?_
    · exact ((h1'.ofReal.const_mul (t : ℂ)).mul_const Complex.I).congr
        (ae_of_all _ fun x => by simp [mul_assoc])
    · exact ((h2.ofReal.const_mul ((t : ℂ) ^ 2)).div_const 2).congr
        (ae_of_all _ fun x => by simp; ring)
  have h_int_poly : ∫ x : ℝ, ((1 : ℂ) + (t : ℂ) * (x : ℂ) * Complex.I -
      ((t : ℂ) * (x : ℂ)) ^ 2 / 2) ∂μ = 1 - (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2 := by
    have h_lin_int : Integrable (fun x : ℝ => (1 : ℂ) + (t : ℂ) * (x : ℂ) * Complex.I) μ :=
      (integrable_const (1 : ℂ)).add (((h1'.ofReal.const_mul (t : ℂ)).mul_const Complex.I).congr
        (ae_of_all _ fun x => by simp [mul_assoc]))
    have h_quad_int : Integrable (fun x : ℝ => ((t : ℂ) * (x : ℂ)) ^ 2 / 2) μ :=
      ((h2.ofReal.const_mul ((t : ℂ) ^ 2)).div_const 2).congr (ae_of_all _ fun x => by simp; ring)
    rw [integral_sub h_lin_int h_quad_int,
      integral_add (integrable_const (1 : ℂ))
        (((h1'.ofReal.const_mul (t : ℂ)).mul_const Complex.I).congr
          (ae_of_all _ fun x => by simp [mul_assoc])),
      integral_const, Complex.real_smul, Measure.real_def, measure_univ, ENNReal.toReal_one,
      Complex.ofReal_one, one_mul]
    have h_t1 : ∫ x : ℝ, (t : ℂ) * (x : ℂ) * Complex.I ∂μ = 0 := by
      have h_eq : (fun x : ℝ => (t : ℂ) * (x : ℂ) * Complex.I) =
          fun x : ℝ => ((t : ℂ) * Complex.I) * (x : ℂ) := funext fun x => by ring
      rw [h_eq, integral_const_mul, integral_complex_ofReal, hmean]
      simp
    have h_t2 : ∫ x : ℝ, ((t : ℂ) * (x : ℂ)) ^ 2 / 2 ∂μ = (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2 := by
      have h_eq : (fun x : ℝ => ((t : ℂ) * (x : ℂ)) ^ 2 / 2) =
          fun x => ((t : ℂ) ^ 2 / 2) * ((x ^ 2 : ℝ) : ℂ) := funext fun x => by push_cast; ring
      rw [h_eq, integral_const_mul, integral_complex_ofReal, hvar]
      push_cast; ring
    rw [h_t1, h_t2, add_zero]
  rw [charFun_apply_real, ← h_int_poly, ← integral_sub h_exp_int h_poly_int]
  calc ‖∫ x : ℝ, (Complex.exp (t * x * Complex.I) -
        (1 + (t : ℂ) * (x : ℂ) * Complex.I - ((t : ℂ) * (x : ℂ)) ^ 2 / 2)) ∂μ‖
    _ ≤ ∫ x : ℝ, ‖Complex.exp (t * x * Complex.I) -
        (1 + (t : ℂ) * (x : ℂ) * Complex.I - ((t : ℂ) * (x : ℂ)) ^ 2 / 2)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, |t * x| ^ 3 / 6 ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          ((h3.const_mul (|t| ^ 3 / 6)).congr (ae_of_all _ fun x => by
            dsimp only; rw [abs_mul, mul_pow]; ring))
          (ae_of_all _ fun x => ?_)
        simpa [mul_comm x t] using norm_exp_mul_I_sub_quadratic (t * x)
    _ = (∫ x : ℝ, |x| ^ 3 ∂μ) * |t| ^ 3 / 6 := by
        have h_eq : (fun x : ℝ => |t * x| ^ 3 / 6) = fun x => (|t| ^ 3 / 6) * |x| ^ 3 := by
          ext x; rw [abs_mul, mul_pow]; ring
        rw [h_eq, integral_const_mul]
        ring

/-! ### Section 2: Fejer kernel and Fourier inversion -/

/-- The Fejer (de la Vallee-Poussin / Jackson) smoothing kernel on `ℝ` with bandwidth `T > 0`:
`K_T(x) = (T / (2π)) * sinc(T x / 2)^2`. -/
noncomputable def fejerKernel (T x : ℝ) : ℝ :=
  (T / (2 * Real.pi)) * (Real.sinc (T * x / 2)) ^ 2

private lemma fejerKernel_nonneg {T : ℝ} (hT : 0 ≤ T) (x : ℝ) : 0 ≤ fejerKernel T x := by
  unfold fejerKernel
  positivity

private lemma fejerKernel_neg (T x : ℝ) : fejerKernel T (-x) = fejerKernel T x := by
  unfold fejerKernel
  rw [mul_neg, neg_div, Real.sinc_neg]

private lemma fejerKernel_le {T : ℝ} (hT : 0 < T) {x : ℝ} (hx : x ≠ 0) :
    fejerKernel T x ≤ 2 / (Real.pi * T * x ^ 2) := by
  unfold fejerKernel
  have hTx : T * x / 2 ≠ 0 := by positivity [hx]
  rw [Real.sinc_of_ne_zero hTx, div_pow]
  have h_sin : (Real.sin (T * x / 2)) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_le_one (T * x / 2)]
  calc (T / (2 * Real.pi)) * ((Real.sin (T * x / 2)) ^ 2 / (T * x / 2) ^ 2)
    _ ≤ (T / (2 * Real.pi)) * (1 / (T * x / 2) ^ 2) := by
        gcongr
    _ = 2 / (Real.pi * T * x ^ 2) := by
        field_simp [hT.ne', hx, Real.pi_ne_zero]

private lemma continuous_fejerKernel (T : ℝ) : Continuous (fejerKernel T) := by
  unfold fejerKernel
  exact continuous_const.mul ((Real.continuous_sinc.comp (by fun_prop)).pow 2)

private lemma integrable_sinc_pi_sq : Integrable (fun x : ℝ => (Real.sinc (Real.pi * x)) ^ 2) := by
  have h_cont : Continuous (fun x : ℝ => (Real.sinc (Real.pi * x)) ^ 2) :=
    (Real.continuous_sinc.comp (by fun_prop)).pow 2
  have h_tail : IntegrableOn (fun x : ℝ => (Real.pi ^ (-2 : ℝ)) * |x| ^ (-2 : ℝ)) { x : ℝ | 1 < |x| } := by
    have h_int_pos : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    have h_eq : { x : ℝ | 1 < |x| } = Set.Iio (-1) ∪ Set.Ioi 1 := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
      rw [lt_abs, lt_neg, or_comm]
    rw [h_eq]
    refine IntegrableOn.union ?_ ?_
    · have h_pre : (fun x : ℝ => -x) ⁻¹' Set.Ioi 1 = Set.Iio (-1) := by ext x; simp
      have h_comp : IntegrableOn (fun x : ℝ => (Real.pi ^ (-2 : ℝ)) * |x| ^ (-2 : ℝ)) (Set.Ioi 1) :=
        (h_int_pos.const_mul (Real.pi ^ (-2 : ℝ))).congr
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
            simp [abs_of_pos (lt_trans zero_lt_one (Set.mem_Ioi.mp hx))])
      rw [← h_pre]
      exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding |>.mpr h_comp).congr
        (ae_of_all _ fun x => by simp)
    · exact (h_int_pos.const_mul (Real.pi ^ (-2 : ℝ))).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
          simp [abs_of_pos (lt_trans zero_lt_one (Set.mem_Ioi.mp hx))])
  have h_g : Integrable (fun x : ℝ => if |x| ≤ 1 then (1 : ℝ) else (Real.pi ^ (-2 : ℝ)) * |x| ^ (-2 : ℝ)) := by
    have h1 : Integrable (Set.indicator { x : ℝ | |x| ≤ 1 } (fun _ => (1 : ℝ))) :=
      (integrableOn_const (hs := by
        have h_sub : { x : ℝ | |x| ≤ 1 } ⊆ Set.Icc (-1) 1 := fun x hx => abs_le.mp hx
        exact (lt_of_le_of_lt (measure_mono h_sub) measure_Icc_lt_top).ne)).integrable_indicator
        (measurableSet_le continuous_abs.measurable measurable_const)
    have h2 : Integrable (Set.indicator { x : ℝ | 1 < |x| } (fun x => (Real.pi ^ (-2 : ℝ)) * |x| ^ (-2 : ℝ))) :=
      h_tail.integrable_indicator (measurableSet_lt measurable_const continuous_abs.measurable)
    refine (h1.add h2).congr (ae_of_all _ fun x => ?_)
    dsimp only [Pi.add_apply]
    by_cases hx : |x| ≤ 1
    · have hx' : ¬ (1 < |x|) := not_lt.mpr hx
      simp [hx, hx']
    · have hx' : 1 < |x| := lt_of_not_ge hx
      simp [hx, hx']
  refine Integrable.mono' h_g h_cont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hx : |x| ≤ 1
  · simp only [hx, ↓reduceIte]
    have := Real.abs_sinc_le_one (Real.pi * x)
    nlinarith [sq_abs (Real.sinc (Real.pi * x)), abs_nonneg (Real.sinc (Real.pi * x))]
  · simp only [hx, ↓reduceIte]
    have hx' : 1 < |x| := lt_of_not_ge hx
    have hx0 : x ≠ 0 := fun h0 => by subst h0; norm_num at hx'
    have hpx : Real.pi * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx0
    rw [Real.sinc_of_ne_zero hpx, div_pow, Real.rpow_neg Real.pi_pos.le, Real.rpow_neg (abs_nonneg x),
      Real.rpow_two, Real.rpow_two, sq_abs]
    calc Real.sin (Real.pi * x) ^ 2 / (Real.pi * x) ^ 2
      _ ≤ 1 / (Real.pi * x) ^ 2 := by gcongr; exact Real.sin_sq_le_one _
      _ = (Real.pi ^ 2)⁻¹ * (x ^ 2)⁻¹ := by ring

private lemma fourierInv_tri (x : ℝ) :
    𝓕⁻ (fun t : ℝ => ((max (0 : ℝ) (1 - |t|) : ℝ) : ℂ)) x =
      ((Real.sinc (Real.pi * x) ^ 2 : ℝ) : ℂ) := by
  rw [Real.fourierInv_eq']
  let g : ℝ → ℂ := fun t =>
    Complex.exp ((2 * Real.pi * t * x : ℝ) * Complex.I) * ((max (0 : ℝ) (1 - |t|) : ℝ) : ℂ)
  have hg_eq : (fun t : ℝ => Complex.exp ((2 * Real.pi * inner ℝ t x : ℝ) * Complex.I) •
      ((max (0 : ℝ) (1 - |t|) : ℝ) : ℂ)) = g := by
    ext t; simp [g, RCLike.inner_apply, smul_eq_mul, mul_assoc, mul_left_comm]
  rw [hg_eq]
  have hg_supp : ∀ t ∉ Set.Icc (-1 : ℝ) 1, g t = 0 := by
    intro t ht
    have h1 : 1 < |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rw [lt_abs]
      rcases ht with h | h
      · right; linarith
      · left; linarith
    have hmax : max (0 : ℝ) (1 - |t|) = 0 := max_eq_left (by linarith)
    simp [g, hmax]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg_supp,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hg_cont : Continuous g := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (-1) 0) (hg_cont.intervalIntegrable 0 1)]
  have h_left : ∫ t in (-1 : ℝ)..0, g t =
      ∫ t in (-1 : ℝ)..0, Complex.exp ((2 * Real.pi * t * x : ℝ) * Complex.I) * ((1 + t : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
    have habs : |t| = -t := abs_of_nonpos ht.2
    have hmax : max (0 : ℝ) (1 - |t|) = 1 + t := by
      rw [habs, sub_neg_eq_add]; exact max_eq_right (by linarith [ht.1])
    simp [g, hmax]
  have h_right : ∫ t in (0 : ℝ)..1, g t =
      ∫ t in (0 : ℝ)..1, Complex.exp ((2 * Real.pi * t * x : ℝ) * Complex.I) * ((1 - t : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have habs : |t| = t := abs_of_nonneg ht.1
    have hmax : max (0 : ℝ) (1 - |t|) = 1 - t := by
      rw [habs]; exact max_eq_right (show (0 : ℝ) ≤ 1 - t by linarith [ht.2])
    simp [g, hmax]
  rw [h_left, h_right]
  by_cases hx : x = 0
  · subst hx
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, Real.sinc_zero]
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    have h1 : ∫ t in (-1 : ℝ)..0, (1 + t) = 1 / 2 := by
      rw [intervalIntegral.integral_add (f := fun _ => (1 : ℝ)) (g := fun t => t)
        intervalIntegrable_const (continuous_id.intervalIntegrable _ _)]
      simp; norm_num
    have h2 : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
      rw [intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun t => t)
        intervalIntegrable_const (continuous_id.intervalIntegrable _ _)]
      simp; norm_num
    rw [h1, h2]
    norm_num
  · let a : ℂ := 2 * Real.pi * x
    have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr hx)
    have hIa : Complex.I * a ≠ 0 := mul_ne_zero Complex.I_ne_zero ha
    have h_deriv_exp : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * a * s))
        (Complex.I * a * Complex.exp (Complex.I * a * t)) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => Complex.I * a * (s : ℂ)) (Complex.I * a * 1) t :=
        (Complex.ofRealCLM.hasDerivAt).const_mul (Complex.I * a)
      simpa [mul_one, mul_comm] using h1.cexp
    let Fp : ℝ → ℂ := fun t => ((1 - (t : ℂ)) / (Complex.I * a) - 1 / a ^ 2) *
      Complex.exp (Complex.I * a * t)
    have hFp : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt Fp
        (Complex.exp ((2 * Real.pi * t * x : ℝ) * Complex.I) * ((1 - t : ℝ) : ℂ)) t := by
      intro t _
      have h_lin : HasDerivAt (fun s : ℝ => (1 - (s : ℂ)) / (Complex.I * a) - 1 / a ^ 2)
          (-(1 / (Complex.I * a))) t := by
        have h1 : HasDerivAt (fun s : ℝ => 1 - (s : ℂ)) (-1) t :=
          Complex.ofRealCLM.hasDerivAt.const_sub (1 : ℂ)
        exact (h1.div_const (Complex.I * a)).sub_const (1 / a ^ 2) |>.congr_deriv (by ring)
      convert h_lin.mul (h_deriv_exp t) using 1
      have h_exp_eq : Complex.exp ((2 * Real.pi * t * x : ℝ) * Complex.I) =
          Complex.exp (Complex.I * a * t) := by
        congr 1; dsimp [a]; push_cast; ring
      rw [h_exp_eq, Complex.ofReal_sub, Complex.ofReal_one]
      field_simp [ha, hIa]
      rw [mul_sub, mul_sub, ← mul_assoc, Complex.I_mul_I]
      ring
    let Fm : ℝ → ℂ := fun t => ((1 + (t : ℂ)) / (Complex.I * a) + 1 / a ^ 2) *
      Complex.exp (Complex.I * a * t)
    have hFm : ∀ t ∈ Set.uIcc (-1 : ℝ) 0, HasDerivAt Fm
        (Complex.exp ((2 * Real.pi * t * x : ℝ) * Complex.I) * ((1 + t : ℝ) : ℂ)) t := by
      intro t _
      have h_lin : HasDerivAt (fun s : ℝ => (1 + (s : ℂ)) / (Complex.I * a) + 1 / a ^ 2)
          (1 / (Complex.I * a)) t := by
        have h1 : HasDerivAt (fun s : ℝ => 1 + (s : ℂ)) 1 t :=
          Complex.ofRealCLM.hasDerivAt.const_add (1 : ℂ)
        exact (h1.div_const (Complex.I * a)).add_const (1 / a ^ 2)
      convert h_lin.mul (h_deriv_exp t) using 1
      have h_exp_eq : Complex.exp ((2 * Real.pi * t * x : ℝ) * Complex.I) =
          Complex.exp (Complex.I * a * t) := by
        congr 1; dsimp [a]; push_cast; ring
      rw [h_exp_eq, Complex.ofReal_add, Complex.ofReal_one]
      field_simp [ha, hIa]
      rw [mul_add, mul_add, ← mul_assoc, Complex.I_mul_I]
      ring
    have hc_p : Continuous (fun t : ℝ => Complex.exp ((2 * Real.pi * t * x : ℝ) * Complex.I) * ((1 - t : ℝ) : ℂ)) := by
      fun_prop
    have hc_m : Continuous (fun t : ℝ => Complex.exp ((2 * Real.pi * t * x : ℝ) * Complex.I) * ((1 + t : ℝ) : ℂ)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFm (hc_m.intervalIntegrable (-1) 0),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hFp (hc_p.intervalIntegrable 0 1)]
    have hpx : Real.pi * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
    rw [Real.sinc_of_ne_zero hpx]
    dsimp [Fp, Fm]
    simp only [Complex.ofReal_one, Complex.ofReal_neg,
      sub_self, zero_div, zero_sub, add_zero, mul_zero, Complex.exp_zero, mul_one,
      add_neg_cancel, zero_add]
    have h_cos : Complex.exp (Complex.I * a) + Complex.exp (-(Complex.I * a)) =
        2 * Complex.cos a := by
      rw [Complex.cos, mul_comm a Complex.I]; field_simp
    have h_sin_sq : 2 - 2 * Complex.cos a = 4 * (Complex.sin (Real.pi * x)) ^ 2 := by
      have ha2 : a = ((Real.pi : ℂ) * (x : ℂ)) + ((Real.pi : ℂ) * (x : ℂ)) := by
        dsimp [a]; ring
      rw [ha2, Complex.cos_add, ← sq, ← sq, Complex.cos_sq']
      ring
    have h_alg : ((1 / (Complex.I * a) + 1 / a ^ 2 - (1 / a ^ 2) * Complex.exp (Complex.I * a * -1)) +
          (-(1 / a ^ 2) * Complex.exp (Complex.I * a) - ((1 - 0) / (Complex.I * a) - 1 / a ^ 2))) =
        (2 - (Complex.exp (Complex.I * a) + Complex.exp (-(Complex.I * a)))) / a ^ 2 := by
      rw [mul_neg_one]; ring
    calc ((1 / (Complex.I * a) + 1 / a ^ 2 - (1 / a ^ 2) * Complex.exp (Complex.I * a * -1)) +
          (-(1 / a ^ 2) * Complex.exp (Complex.I * a) - ((1 - 0) / (Complex.I * a) - 1 / a ^ 2)))
      _ = (2 - (Complex.exp (Complex.I * a) + Complex.exp (-(Complex.I * a)))) / a ^ 2 := h_alg
      _ = (2 - 2 * Complex.cos a) / a ^ 2 := by rw [h_cos]
      _ = 4 * (Complex.sin (Real.pi * x)) ^ 2 / (2 * ((Real.pi * x : ℝ) : ℂ)) ^ 2 := by
          rw [h_sin_sq]; dsimp [a]; push_cast; ring
      _ = (((Real.sin (Real.pi * x) / (Real.pi * x)) ^ 2 : ℝ) : ℂ) := by
          simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sin, Complex.ofReal_mul]
          field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hx]
          ring

private lemma integrable_fejerKernel {T : ℝ} (hT : 0 < T) : Integrable (fejerKernel T) := by
  have h_eq : fejerKernel T = fun x => (T / (2 * Real.pi)) *
      (Real.sinc (Real.pi * (T / (2 * Real.pi) * x))) ^ 2 := by
    ext x
    unfold fejerKernel
    congr 2
    field_simp [Real.pi_ne_zero]
  rw [h_eq]
  have h_scale : T / (2 * Real.pi) ≠ 0 := by positivity
  exact (integrable_sinc_pi_sq.comp_mul_left' h_scale).const_mul _

private lemma integral_fejerKernel_mul_exp {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ∫ x : ℝ, (fejerKernel T x : ℂ) * Complex.exp (-(t * x * Complex.I)) =
      ((max (0 : ℝ) (1 - |t| / T) : ℝ) : ℂ) := by
  let tri : ℝ → ℂ := fun u => ((max (0 : ℝ) (1 - |u|) : ℝ) : ℂ)
  have htri_cont : Continuous tri := by fun_prop
  have htri_int : Integrable tri := by
    have h_supp : ∀ u ∉ Set.Icc (-1 : ℝ) 1, tri u = 0 := by
      intro u hu
      have h1 : 1 < |u| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
        rw [lt_abs]
        rcases hu with h | h
        · right; linarith
        · left; linarith
      simp [tri, max_eq_left (by linarith : 1 - |u| ≤ 0)]
    have h_ind : tri = Set.indicator (Set.Icc (-1 : ℝ) 1) tri := by
      ext u; by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hu, h_supp]
    rw [h_ind]
    exact (htri_cont.continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have h_fourier_tri : 𝓕 tri = fun x : ℝ => ((Real.sinc (Real.pi * x) ^ 2 : ℝ) : ℂ) := by
    ext x
    rw [← neg_neg x, ← Real.fourierInv_eq_fourier_neg, neg_neg]
    have h_even : 𝓕⁻ tri (-x) = 𝓕⁻ tri x := by
      rw [Real.fourierInv_eq', Real.fourierInv_eq']
      have h_neg := Measure.integral_comp_smul (volume : Measure ℝ) (fun u : ℝ =>
        Complex.exp ((2 * Real.pi * inner ℝ u (-x) : ℝ) * Complex.I) • tri u) (-1 : ℝ)
      simp only [neg_smul, one_smul, inv_neg, inv_one, abs_neg, abs_one, Module.finrank_self,
        pow_one, one_smul] at h_neg
      rw [← h_neg]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      simp [tri, abs_neg, mul_neg]
    rw [h_even]
    exact fourierInv_tri x
  have h_int_F : Integrable (𝓕 tri) := by
    rw [h_fourier_tri]
    exact integrable_sinc_pi_sq.ofReal
  have h_inv := htri_cont.fourier_fourierInv_eq htri_int h_int_F
  -- Actually we want 𝓕 (𝓕⁻ tri) = tri, wait: h_inv is 𝓕 (𝓕⁻ tri) = tri,
  -- and 𝓕⁻ tri x = (sinc (pi x)^2 : ℂ), so 𝓕 (fun x => (sinc (pi x)^2 : ℂ)) u = tri u!
  have h_spec : ∀ u : ℝ, ∫ x : ℝ, Complex.exp (-((2 * Real.pi * x * u : ℝ) : ℂ) * Complex.I) *
      ((Real.sinc (Real.pi * x) ^ 2 : ℝ) : ℂ) = tri u := by
    intro u
    have h_eq_u := congr_fun h_inv u
    have h_fInv : 𝓕⁻ tri = fun x : ℝ => ((Real.sinc (Real.pi * x) ^ 2 : ℝ) : ℂ) :=
      funext fourierInv_tri
    rw [h_fInv, Real.fourier_eq'] at h_eq_u
    rw [← h_eq_u]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    congr 2
    ring
  have h_sub := h_spec (t / T)
  have hc_pos : 0 < T / (2 * Real.pi) := by positivity
  have h_comp : ∫ x : ℝ, (fejerKernel T x : ℂ) * Complex.exp (-(t * x * Complex.I)) =
      (T / (2 * Real.pi)) • ∫ x : ℝ,
        Complex.exp (-((2 * Real.pi * (T / (2 * Real.pi) * x) * (t / T) : ℝ) : ℂ) * Complex.I) *
          ((Real.sinc (Real.pi * (T / (2 * Real.pi) * x)) ^ 2 : ℝ) : ℂ) := by
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    unfold fejerKernel
    rw [Complex.real_smul]
    have h1 : Real.pi * (T / (2 * Real.pi) * x) = T * x / 2 := by field_simp [Real.pi_ne_zero]
    have h2 : Complex.exp (-((2 * Real.pi * (T / (2 * Real.pi) * x) * (t / T) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(t * x * Complex.I)) := by
      congr 1
      have h2r : 2 * Real.pi * (T / (2 * Real.pi) * x) * (t / T) = t * x := by
        field_simp [Real.pi_ne_zero, hT.ne']
      rw [h2r]; push_cast; ring
    rw [h1, h2, Complex.ofReal_mul]
    rw [mul_comm (Complex.exp _), ← mul_assoc]
  rw [h_comp]
  have h_chg := Measure.integral_comp_smul (volume : Measure ℝ) (fun y : ℝ =>
    Complex.exp (-((2 * Real.pi * y * (t / T) : ℝ) : ℂ) * Complex.I) *
      ((Real.sinc (Real.pi * y) ^ 2 : ℝ) : ℂ)) (T / (2 * Real.pi))
  simp only [smul_eq_mul, Module.finrank_self, pow_one] at h_chg
  rw [h_chg, smul_smul, abs_of_pos (inv_pos.mpr hc_pos), mul_inv_cancel₀ hc_pos.ne', one_smul, h_sub]
  simp [tri, abs_div, abs_of_pos hT]

private lemma integral_fejerKernel_eq_one {T : ℝ} (hT : 0 < T) :
    ∫ x : ℝ, fejerKernel T x = 1 := by
  have h := integral_fejerKernel_mul_exp hT 0
  simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one,
    abs_zero, zero_div, sub_zero, zero_le_one, max_eq_right, Complex.ofReal_one] at h
  rw [integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

/-! ### Section 3: Esseen's smoothing inequality -/

private lemma fejerKernel_le_const {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    fejerKernel T x ≤ T / (2 * Real.pi) := by
  unfold fejerKernel
  have h_sinc : (Real.sinc (T * x / 2)) ^ 2 ≤ 1 := by
    have := Real.abs_sinc_le_one (T * x / 2)
    nlinarith [sq_abs (Real.sinc (T * x / 2)), abs_nonneg (Real.sinc (T * x / 2))]
  calc (T / (2 * Real.pi)) * (Real.sinc (T * x / 2)) ^ 2
    _ ≤ (T / (2 * Real.pi)) * 1 := mul_le_mul_of_nonneg_left h_sinc (by positivity)
    _ = T / (2 * Real.pi) := mul_one _

private lemma fejerKernel_fourier_repr {T : ℝ} (hT : 0 < T) (y : ℝ) :
    (fejerKernel T y : ℂ) = (1 / (2 * Real.pi : ℂ)) *
      ∫ t in Set.Ioo (-T) T, ((max (0 : ℝ) (1 - |t| / T) : ℝ) : ℂ) *
        Complex.exp (t * y * Complex.I) := by
  let f : ℝ → ℂ := fun x => (fejerKernel T x : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp (continuous_fejerKernel T)
  have hf_int : Integrable f := (integrable_fejerKernel hT).ofReal
  have hF_eq : 𝓕 f = fun w : ℝ => ((max (0 : ℝ) (1 - |2 * Real.pi * w| / T) : ℝ) : ℂ) := by
    ext w
    rw [Real.fourier_eq']
    have h_integrand : (fun x : ℝ => Complex.exp ((↑(-2 * Real.pi * inner ℝ x w) * Complex.I)) • f x) =
        fun x : ℝ => (fejerKernel T x : ℂ) * Complex.exp (-((2 * Real.pi * w : ℝ) * x * Complex.I)) := by
      ext x
      simp only [f, smul_eq_mul, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
      rw [mul_comm (Complex.exp _)]
      congr 2
      ring
    rw [h_integrand, integral_fejerKernel_mul_exp hT (2 * Real.pi * w)]
  have hF_int : Integrable (𝓕 f) := by
    rw [hF_eq]
    have hF_cont : Continuous (fun w : ℝ => ((max (0 : ℝ) (1 - |2 * Real.pi * w| / T) : ℝ) : ℂ)) := by
      fun_prop
    let M : ℝ := T / (2 * Real.pi)
    have h_supp : ∀ w ∉ Set.Icc (-M) M,
        ((max (0 : ℝ) (1 - |2 * Real.pi * w| / T) : ℝ) : ℂ) = 0 := by
      intro w hw
      have h1 : M < |w| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
        rw [lt_abs]
        rcases hw with h | h
        · right; linarith
        · left; linarith
      have h2 : T < |2 * Real.pi * w| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        calc T = 2 * Real.pi * M := by dsimp [M]; field_simp [Real.pi_ne_zero]
          _ < 2 * Real.pi * |w| := mul_lt_mul_of_pos_left h1 (by positivity)
      have h3 : 1 - |2 * Real.pi * w| / T ≤ 0 := by
        rw [sub_nonpos, one_le_div hT]
        exact h2.le
      rw [max_eq_left h3, Complex.ofReal_zero]
    have h_ind : (fun w : ℝ => ((max (0 : ℝ) (1 - |2 * Real.pi * w| / T) : ℝ) : ℂ)) =
        Set.indicator (Set.Icc (-M) M) (fun w => ((max (0 : ℝ) (1 - |2 * Real.pi * w| / T) : ℝ) : ℂ)) := by
      ext w
      by_cases hw : w ∈ Set.Icc (-M) M
      · simp [hw]
      · simp only [Set.indicator_of_notMem hw]; exact h_supp w hw
    rw [h_ind]
    exact (hF_cont.continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have h_inv := congr_fun (hf_cont.fourierInv_fourier_eq hf_int hF_int) y
  dsimp only [f] at h_inv
  rw [← h_inv, Real.fourierInv_eq', hF_eq]
  have h_chg := Measure.integral_comp_smul (volume : Measure ℝ) (fun t : ℝ =>
    ((max (0 : ℝ) (1 - |t| / T) : ℝ) : ℂ) * Complex.exp (t * y * Complex.I)) (2 * Real.pi)
  simp only [smul_eq_mul, Module.finrank_self, pow_one] at h_chg
  have h_eq_integrand : (fun w : ℝ =>
      Complex.exp (((2 * Real.pi * inner ℝ w y : ℝ) : ℂ) * Complex.I) •
        ((max (0 : ℝ) (1 - |2 * Real.pi * w| / T) : ℝ) : ℂ)) =
      fun w => ((max (0 : ℝ) (1 - |2 * Real.pi * w| / T) : ℝ) : ℂ) *
        Complex.exp ((2 * Real.pi * w : ℝ) * y * Complex.I) := by
    ext w
    simp only [smul_eq_mul, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [mul_comm (Complex.exp _)]
    congr 2
    ring
  rw [h_eq_integrand, h_chg]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [abs_of_pos (inv_pos.mpr h2pi_pos), Complex.real_smul]
  have h_supp_t : ∀ t ∉ Set.Ioo (-T) T,
      ((max (0 : ℝ) (1 - |t| / T) : ℝ) : ℂ) * Complex.exp (t * y * Complex.I) = 0 := by
    intro t ht
    have h1 : T ≤ |t| := by
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
      rw [le_abs]
      rcases ht with h | h
      · right; linarith
      · left; linarith
    have h2 : 1 - |t| / T ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hT, one_mul]; exact h1
    simp [max_eq_left h2]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h_supp_t]
  push_cast
  ring

private lemma fejerKernel_tail_le {T : ℝ} (hT : 0 < T) {δ : ℝ} (hδ : 0 < δ) :
    ∫ y in (Set.Icc (-δ) δ)ᶜ, fejerKernel T y ≤ 4 / (Real.pi * T * δ) := by
  have h_compl : (Set.Icc (-δ) δ)ᶜ = Set.Iio (-δ) ∪ Set.Ioi δ := by
    ext y; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      not_and_or, not_le]
  rw [h_compl, setIntegral_union (Set.disjoint_left.mpr fun y hy1 hy2 => by linarith [Set.mem_Iio.mp hy1, Set.mem_Ioi.mp hy2])
    measurableSet_Ioi (integrable_fejerKernel hT).integrableOn (integrable_fejerKernel hT).integrableOn]
  have h_left : ∫ y in Set.Iio (-δ), fejerKernel T y = ∫ y in Set.Ioi δ, fejerKernel T y := by
    have h_pre : (fun y : ℝ => -y) ⁻¹' Set.Ioi δ = Set.Iio (-δ) := by ext y; simp
    rw [← h_pre]
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fejerKernel T) (Set.Ioi δ)
    rw [← this]
    refine setIntegral_congr_fun (measurableSet_Ioi.preimage measurable_neg) fun y _ => ?_
    exact (fejerKernel_neg T y).symm
  rw [h_left]
  have h_pos_bound : ∫ y in Set.Ioi δ, fejerKernel T y ≤ 2 / (Real.pi * T * δ) := by
    have h_rpow_int : IntegrableOn (fun y : ℝ => (2 / (Real.pi * T)) * y ^ (-2 : ℝ)) (Set.Ioi δ) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hδ).const_mul _
    have h_rpow_val : ∫ y in Set.Ioi δ, (2 / (Real.pi * T)) * y ^ (-2 : ℝ) = 2 / (Real.pi * T * δ) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hδ]
      have h_eq : δ ^ (-2 + 1 : ℝ) = δ⁻¹ := by norm_num; rw [Real.rpow_neg_one]
      rw [h_eq]
      field_simp [hT.ne', hδ.ne', Real.pi_ne_zero]
      ring
    rw [← h_rpow_val]
    refine setIntegral_mono_on (integrable_fejerKernel hT).integrableOn h_rpow_int measurableSet_Ioi fun y hy => ?_
    have hy_pos : 0 < y := lt_trans hδ (Set.mem_Ioi.mp hy)
    have h_le := fejerKernel_le hT hy_pos.ne'
    calc fejerKernel T y ≤ 2 / (Real.pi * T * y ^ 2) := h_le
      _ = (2 / (Real.pi * T)) * y ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hy_pos.le, Real.rpow_two]; ring
  calc (∫ y in Set.Ioi δ, fejerKernel T y) + ∫ x in Set.Ioi δ, fejerKernel T x
    _ = 2 * ∫ y in Set.Ioi δ, fejerKernel T y := (two_mul _).symm
    _ ≤ 2 * (2 / (Real.pi * T * δ)) := by gcongr
    _ = 4 / (Real.pi * T * δ) := by ring

private lemma integral_odd_fejerKernel {T δ : ℝ} (_hT : 0 < T) (hδ : 0 ≤ δ) :
    ∫ y in Set.Icc (-δ) δ, y * fejerKernel T y = 0 := by
  have h_int : IntegrableOn (fun y : ℝ => y * fejerKernel T y) (Set.Icc (-δ) δ) := by
    refine ContinuousOn.integrableOn_Icc ?_
    exact (continuous_id.mul (continuous_fejerKernel T)).continuousOn
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
  have h_neg : ∫ y in (-δ)..δ, y * fejerKernel T y = - ∫ y in (-δ)..δ, y * fejerKernel T y := by
    have h_comp := intervalIntegral.integral_comp_neg (fun y : ℝ => y * fejerKernel T y) (a := -δ) (b := δ)
    simp only [neg_neg] at h_comp
    nth_rw 2 [← h_comp]
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [fejerKernel_neg]; ring
  linarith

/-- **Esseen's smoothing inequality**: for probability measures `μ, ν` on `ℝ` where `cdf ν` is
`L`-Lipschitz (`L > 0`), and any `T > 0`,
`|cdf μ x - cdf ν x| ≤ (2 / π) ∫_{-T}^T (‖charFun μ t - charFun ν t‖ / |t|) dt + 24 L / (π T)`. -/
theorem esseen_smoothing {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : ℝ} (hL : 0 < L) (hLip : ∀ x y : ℝ, |cdf ν x - cdf ν y| ≤ L * |x - y|)
    {T : ℝ} (hT : 0 < T)
    (hInt : IntegrableOn (fun t : ℝ => ‖charFun μ t - charFun ν t‖ / |t|) (Set.Ioo (-T) T)) :
    ∀ x : ℝ, |cdf μ x - cdf ν x| ≤
      (2 / Real.pi) * (∫ t in Set.Ioo (-T) T, ‖charFun μ t - charFun ν t‖ / |t|) +
        24 * L / (Real.pi * T) := by
  let H : ℝ → ℝ := fun x => cdf μ x - cdf ν x
  let H_T : ℝ → ℝ := fun x => ∫ y : ℝ, H (x - y) * fejerKernel T y
  have hH_bound : ∀ x : ℝ, |H x| ≤ 1 := fun x => by
    have h1 := cdf_nonneg (μ := μ) x
    have h2 := cdf_le_one (μ := μ) x
    have h3 := cdf_nonneg (μ := ν) x
    have h4 := cdf_le_one (μ := ν) x
    rw [abs_le]; constructor <;> linarith
  have hH_meas : Measurable H := (cdf μ).mono.measurable.sub (cdf ν).mono.measurable
  have hHT_int : ∀ x : ℝ, Integrable (fun y : ℝ => H (x - y) * fejerKernel T y) := by
    intro x
    refine Integrable.mono' (integrable_fejerKernel hT)
      ((hH_meas.comp (measurable_const.sub measurable_id)).mul
        (continuous_fejerKernel T).measurable).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fejerKernel_nonneg hT.le y)]
    calc |H (x - y)| * fejerKernel T y ≤ 1 * fejerKernel T y :=
          mul_le_mul_of_nonneg_right (hH_bound _) (fejerKernel_nonneg hT.le y)
      _ = fejerKernel T y := one_mul _
  -- Step 1: Bound |H_T x| <= (1 / pi) * ∫_{-T}^T ‖charFun μ t - charFun ν t‖ / |t|
  let M : ℝ := (1 / Real.pi) * ∫ t in Set.Ioo (-T) T, ‖charFun μ t - charFun ν t‖ / |t|
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun _ _ => by positivity)
  have hHT_bound : ∀ x : ℝ, |H_T x| ≤ M := by
    have h_diff_bound : ∀ a x : ℝ, a < x → |H_T x - H_T a| ≤ M := by
      intro a x hax
      have h_cdf_diff : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
          ∫ y : ℝ, (cdf ρ (x - y) - cdf ρ (a - y)) * fejerKernel T y =
            ∫ u in Set.Ioc a x, ∫ w : ℝ, fejerKernel T (u - w) ∂ρ := by
        intro ρ _
        have h_sub_eq : ∀ y : ℝ, cdf ρ (x - y) - cdf ρ (a - y) =
            ∫ w : ℝ, Set.indicator (Set.Ioc (a - y) (x - y)) (fun _ => (1 : ℝ)) w ∂ρ := by
          intro y
          rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
            cdf_eq_real ρ (x - y), cdf_eq_real ρ (a - y), Measure.real_def, Measure.real_def]
          have h_le : a - y ≤ x - y := by linarith
          have h_sdiff : Set.Iic (x - y) \ Set.Iic (a - y) = Set.Ioc (a - y) (x - y) := by
            ext w; simp
          rw [← ENNReal.toReal_sub_of_le (measure_mono (Set.Iic_subset_Iic.mpr h_le))
            (measure_ne_top ρ _), ← measure_sdiff (Set.Iic_subset_Iic.mpr h_le)
            measurableSet_Iic.nullMeasurableSet (measure_ne_top ρ _), h_sdiff, Measure.real_def]
        have h_prod_int : Integrable (fun p : ℝ × ℝ =>
            Set.indicator { p : ℝ × ℝ | a < p.1 + p.2 ∧ p.1 + p.2 ≤ x }
              (fun p => fejerKernel T p.2) p) (ρ.prod volume) := by
          refine Integrable.mono' ((integrable_const (1 : ℝ)).mul_prod (integrable_fejerKernel hT)) ?_ ?_
          · refine Measurable.aestronglyMeasurable ?_
            refine Measurable.indicator ((continuous_fejerKernel T).measurable.comp measurable_snd) ?_
            exact (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
              (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
          · refine ae_of_all _ fun p => ?_
            rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => fejerKernel_nonneg hT.le _) _)]
            by_cases hp : p ∈ { p : ℝ × ℝ | a < p.1 + p.2 ∧ p.1 + p.2 ≤ x }
            · simp [hp]
            · simp [hp, fejerKernel_nonneg hT.le p.2]
        have h_lhs : ∫ y : ℝ, (cdf ρ (x - y) - cdf ρ (a - y)) * fejerKernel T y =
            ∫ p : ℝ × ℝ, Set.indicator { p : ℝ × ℝ | a < p.1 + p.2 ∧ p.1 + p.2 ≤ x }
              (fun p => fejerKernel T p.2) p ∂(ρ.prod volume) := by
          rw [integral_prod_symm _ h_prod_int]
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only
          rw [h_sub_eq y, ← integral_mul_const]
          refine integral_congr_ae (ae_of_all _ fun w => ?_)
          by_cases hw : w ∈ Set.Ioc (a - y) (x - y)
          · have hw' : a < w + y ∧ w + y ≤ x := ⟨by linarith [hw.1], by linarith [hw.2]⟩
            simp [hw, hw']
          · have hw' : ¬(a < w + y ∧ w + y ≤ x) := fun ⟨h1, h2⟩ => hw ⟨by linarith, by linarith⟩
            simp [hw, hw']
        have h_rhs : ∫ u in Set.Ioc a x, ∫ w : ℝ, fejerKernel T (u - w) ∂ρ =
            ∫ p : ℝ × ℝ, Set.indicator { p : ℝ × ℝ | a < p.1 + p.2 ∧ p.1 + p.2 ≤ x }
              (fun p => fejerKernel T p.2) p ∂(ρ.prod volume) := by
          have : IsFiniteMeasure (volume.restrict (Set.Ioc a x)) :=
            ⟨by simp [Real.volume_Ioc]⟩
          have h_prod_Ioc : Integrable (fun p : ℝ × ℝ => fejerKernel T (p.2 - p.1))
              (ρ.prod (volume.restrict (Set.Ioc a x))) := by
            refine Integrable.of_bound
              ((continuous_fejerKernel T).measurable.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable
              (T / (2 * Real.pi)) (ae_of_all _ fun p => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (fejerKernel_nonneg hT.le _)]
            exact fejerKernel_le_const hT.le _
          rw [← integral_prod_symm _ h_prod_Ioc, integral_prod _ h_prod_Ioc, integral_prod _ h_prod_int]
          refine integral_congr_ae (ae_of_all _ fun w => ?_)
          have h_trans' : ∫ u in Set.Ioc a x, fejerKernel T (u - w) =
              ∫ y : ℝ, Set.indicator (Set.Ioc a x) (fun u => fejerKernel T (u - w)) (y + w) := by
            rw [← integral_indicator measurableSet_Ioc, ← integral_add_right_eq_self _ w]
          dsimp only
          rw [h_trans']
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          by_cases hy : y + w ∈ Set.Ioc a x
          · have hy' : a < w + y ∧ w + y ≤ x := ⟨by linarith [hy.1], by linarith [hy.2]⟩
            simp [hy, hy']
          · have hy' : ¬(a < w + y ∧ w + y ≤ x) := fun ⟨h1, h2⟩ => hy ⟨by linarith, by linarith⟩
            simp [hy, hy']
        rw [h_lhs, h_rhs]
      have h_HT_diff : H_T x - H_T a =
          ∫ u in Set.Ioc a x, (∫ w : ℝ, fejerKernel T (u - w) ∂μ - ∫ w : ℝ, fejerKernel T (u - w) ∂ν) := by
        have h_int_x_μ : Integrable (fun y : ℝ => cdf μ (x - y) * fejerKernel T y) :=
          Integrable.mono' (integrable_fejerKernel hT)
            (((cdf μ).mono.measurable.comp (measurable_const.sub measurable_id)).mul
              (continuous_fejerKernel T).measurable).aestronglyMeasurable
            (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cdf_nonneg _ _),
                abs_of_nonneg (fejerKernel_nonneg hT.le y)]
              exact mul_le_of_le_one_left (fejerKernel_nonneg hT.le y) (cdf_le_one _ _))
        have h_int_x_ν : Integrable (fun y : ℝ => cdf ν (x - y) * fejerKernel T y) :=
          Integrable.mono' (integrable_fejerKernel hT)
            (((cdf ν).mono.measurable.comp (measurable_const.sub measurable_id)).mul
              (continuous_fejerKernel T).measurable).aestronglyMeasurable
            (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cdf_nonneg _ _),
                abs_of_nonneg (fejerKernel_nonneg hT.le y)]
              exact mul_le_of_le_one_left (fejerKernel_nonneg hT.le y) (cdf_le_one _ _))
        have h_int_a_μ : Integrable (fun y : ℝ => cdf μ (a - y) * fejerKernel T y) :=
          Integrable.mono' (integrable_fejerKernel hT)
            (((cdf μ).mono.measurable.comp (measurable_const.sub measurable_id)).mul
              (continuous_fejerKernel T).measurable).aestronglyMeasurable
            (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cdf_nonneg _ _),
                abs_of_nonneg (fejerKernel_nonneg hT.le y)]
              exact mul_le_of_le_one_left (fejerKernel_nonneg hT.le y) (cdf_le_one _ _))
        have h_int_a_ν : Integrable (fun y : ℝ => cdf ν (a - y) * fejerKernel T y) :=
          Integrable.mono' (integrable_fejerKernel hT)
            (((cdf ν).mono.measurable.comp (measurable_const.sub measurable_id)).mul
              (continuous_fejerKernel T).measurable).aestronglyMeasurable
            (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cdf_nonneg _ _),
                abs_of_nonneg (fejerKernel_nonneg hT.le y)]
              exact mul_le_of_le_one_left (fejerKernel_nonneg hT.le y) (cdf_le_one _ _))
        have h_split : H_T x - H_T a =
            (∫ y : ℝ, (cdf μ (x - y) - cdf μ (a - y)) * fejerKernel T y) -
              (∫ y : ℝ, (cdf ν (x - y) - cdf ν (a - y)) * fejerKernel T y) := by
          dsimp [H_T, H]
          simp_rw [sub_mul]
          rw [integral_sub h_int_x_μ h_int_x_ν, integral_sub h_int_a_μ h_int_a_ν,
            integral_sub h_int_x_μ h_int_a_μ, integral_sub h_int_x_ν h_int_a_ν]
          ring
        rw [h_split, h_cdf_diff μ, h_cdf_diff ν]
        have : IsFiniteMeasure (volume.restrict (Set.Ioc a x)) := ⟨by simp [Real.volume_Ioc]⟩
        have h_int_u_μ : IntegrableOn (fun u : ℝ => ∫ w : ℝ, fejerKernel T (u - w) ∂μ) (Set.Ioc a x) := by
          refine Integrable.of_bound ?_ (T / (2 * Real.pi)) (ae_of_all _ fun u => ?_)
          · exact ((continuous_fejerKernel T).measurable.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => fejerKernel_nonneg hT.le _)]
            calc ∫ w : ℝ, fejerKernel T (u - w) ∂μ ≤ ∫ _w : ℝ, (T / (2 * Real.pi)) ∂μ :=
                  integral_mono_of_nonneg (ae_of_all _ fun _ => fejerKernel_nonneg hT.le _)
                    (integrable_const _) (ae_of_all _ fun w => fejerKernel_le_const hT.le _)
              _ = T / (2 * Real.pi) := by simp
        have h_int_u_ν : IntegrableOn (fun u : ℝ => ∫ w : ℝ, fejerKernel T (u - w) ∂ν) (Set.Ioc a x) := by
          refine Integrable.of_bound ?_ (T / (2 * Real.pi)) (ae_of_all _ fun u => ?_)
          · exact ((continuous_fejerKernel T).measurable.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => fejerKernel_nonneg hT.le _)]
            calc ∫ w : ℝ, fejerKernel T (u - w) ∂ν ≤ ∫ _w : ℝ, (T / (2 * Real.pi)) ∂ν :=
                  integral_mono_of_nonneg (ae_of_all _ fun _ => fejerKernel_nonneg hT.le _)
                    (integrable_const _) (ae_of_all _ fun w => fejerKernel_le_const hT.le _)
              _ = T / (2 * Real.pi) := by simp
        exact (integral_sub h_int_u_μ h_int_u_ν).symm
      -- Now express the integrand in terms of charFun via fejerKernel_fourier_repr
      have h_fourier_u : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (u : ℝ),
          ((∫ w : ℝ, fejerKernel T (u - w) ∂ρ : ℝ) : ℂ) = (1 / (2 * Real.pi : ℂ)) *
            ∫ t in Set.Ioo (-T) T, ((max (0 : ℝ) (1 - |t| / T) : ℝ) : ℂ) *
              Complex.exp (t * u * Complex.I) * charFun ρ (-t) := by
        intro ρ _ u
        rw [← integral_complex_ofReal]
        have h_eq1 : (fun w : ℝ => (fejerKernel T (u - w) : ℂ)) = fun w : ℝ =>
            (1 / (2 * Real.pi : ℂ)) * ∫ t in Set.Ioo (-T) T,
              ((max (0 : ℝ) (1 - |t| / T) : ℝ) : ℂ) * Complex.exp (t * ((u - w : ℝ) : ℂ) * Complex.I) := by
          ext w
          simpa using fejerKernel_fourier_repr hT (u - w)
        rw [h_eq1, integral_const_mul]
        congr 1
        have : IsFiniteMeasure (volume.restrict (Set.Ioo (-T) T)) := ⟨by simp [Real.volume_Ioo]⟩
        have h_fub : Integrable (fun p : ℝ × ℝ =>
            ((max (0 : ℝ) (1 - |p.2| / T) : ℝ) : ℂ) * Complex.exp (p.2 * (u - p.1) * Complex.I))
            (ρ.prod (volume.restrict (Set.Ioo (-T) T))) := by
          refine Integrable.of_bound ?_ 1 (ae_of_all _ fun p => ?_)
          · exact (by fun_prop : Continuous (fun p : ℝ × ℝ =>
              ((max (0 : ℝ) (1 - |p.2| / T) : ℝ) : ℂ) *
                Complex.exp (p.2 * (u - p.1) * Complex.I))).measurable.aestronglyMeasurable
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              show (p.2 : ℂ) * ((u : ℂ) - (p.1 : ℂ)) * Complex.I =
                ((p.2 * (u - p.1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one, abs_le]
            constructor
            · exact le_trans (by norm_num) (le_max_left 0 _)
            · exact max_le (by norm_num) (sub_le_self 1 (by positivity))
        simp_rw [Complex.ofReal_sub]
        rw [← integral_prod _ h_fub, integral_prod_symm _ h_fub]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        dsimp only
        have h_exp_split : (fun w : ℝ => ((max (0 : ℝ) (1 - |t| / T) : ℝ) : ℂ) *
            Complex.exp (t * (u - w) * Complex.I)) =
            fun w : ℝ => (((max (0 : ℝ) (1 - |t| / T) : ℝ) : ℂ) * Complex.exp (t * u * Complex.I)) *
              Complex.exp (((-t : ℝ) : ℂ) * (w : ℂ) * Complex.I) := by
          ext w
          rw [mul_assoc ((max (0 : ℝ) (1 - |t| / T) : ℝ) : ℂ), ← Complex.exp_add]
          congr 2; push_cast; ring
        rw [h_exp_split, integral_const_mul, charFun_apply_real]
      have h_HT_complex : ((H_T x - H_T a : ℝ) : ℂ) = (1 / (2 * Real.pi : ℂ)) *
          ∫ t in Set.Ioo (-T) T, ((max (0 : ℝ) (1 - |t| / T) : ℝ) : ℂ) *
            (charFun μ (-t) - charFun ν (-t)) *
            (∫ u in Set.Ioc a x, Complex.exp (t * u * Complex.I)) := by
        rw [h_HT_diff, ← integral_complex_ofReal]
        simp_rw [Complex.ofReal_sub, h_fourier_u μ, h_fourier_u ν, ← mul_sub]
        rw [integral_const_mul]
        congr 1
        have : IsFiniteMeasure (volume.restrict (Set.Ioc a x)) := ⟨by simp [Real.volume_Ioc]⟩
        have : IsFiniteMeasure (volume.restrict (Set.Ioo (-T) T)) := ⟨by simp [Real.volume_Ioo]⟩
        have h_fub2 : Integrable (fun p : ℝ × ℝ =>
            ((max (0 : ℝ) (1 - |p.2| / T) : ℝ) : ℂ) * Complex.exp (p.2 * p.1 * Complex.I) *
              (charFun μ (-p.2) - charFun ν (-p.2)))
            ((volume.restrict (Set.Ioc a x)).prod (volume.restrict (Set.Ioo (-T) T))) := by
          refine Integrable.of_bound ?_ 2 (ae_of_all _ fun p => ?_)
          · refine Measurable.aestronglyMeasurable ?_
            have hm1 : Measurable (fun p : ℝ × ℝ => ((max (0 : ℝ) (1 - |p.2| / T) : ℝ) : ℂ) *
                Complex.exp (p.2 * p.1 * Complex.I)) := (by fun_prop : Continuous _).measurable
            have hm2 : Measurable (fun p : ℝ × ℝ => charFun μ (-p.2) - charFun ν (-p.2)) :=
              ((measurable_charFun.comp measurable_neg).sub (measurable_charFun.comp measurable_neg)).comp measurable_snd
            exact hm1.mul hm2
          · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              show (p.2 : ℂ) * (p.1 : ℂ) * Complex.I = ((p.2 * p.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            have h_max_le : |max (0 : ℝ) (1 - |p.2| / T)| ≤ 1 := by
              rw [abs_of_nonneg (le_max_left _ _)]
              exact max_le (by norm_num) (sub_le_self 1 (by positivity))
            have h_cf_le : ‖charFun μ (-p.2) - charFun ν (-p.2)‖ ≤ 2 := by
              calc ‖charFun μ (-p.2) - charFun ν (-p.2)‖
                _ ≤ ‖charFun μ (-p.2)‖ + ‖charFun ν (-p.2)‖ := norm_sub_le _ _
                _ ≤ 1 + 1 := add_le_add (norm_charFun_le_one _) (norm_charFun_le_one _)
                _ = 2 := by norm_num
            nlinarith [abs_nonneg (max (0 : ℝ) (1 - |p.2| / T)), norm_nonneg (charFun μ (-p.2) - charFun ν (-p.2))]
        have h_sub_int : (fun u : ℝ =>
            (∫ t in Set.Ioo (-T) T, ((max (0 : ℝ) (1 - |t| / T) : ℝ) : ℂ) *
              Complex.exp (t * u * Complex.I) * charFun μ (-t)) -
            (∫ t in Set.Ioo (-T) T, ((max (0 : ℝ) (1 - |t| / T) : ℝ) : ℂ) *
              Complex.exp (t * u * Complex.I) * charFun ν (-t))) =
            fun u : ℝ => ∫ t in Set.Ioo (-T) T, ((max (0 : ℝ) (1 - |t| / T) : ℝ) : ℂ) *
              Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I) * (charFun μ (-t) - charFun ν (-t)) := by
          ext u
          have hi1 : IntegrableOn (fun t : ℝ => ((max (0 : ℝ) (1 - |t| / T) : ℝ) : ℂ) *
              Complex.exp (t * u * Complex.I) * charFun μ (-t)) (Set.Ioo (-T) T) := by
            refine Integrable.of_bound ?_ 1 (ae_of_all _ fun t => ?_)
            · exact ((by fun_prop : Continuous _).measurable.mul
                (measurable_charFun.comp measurable_neg)).aestronglyMeasurable
            · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                show (t : ℂ) * (u : ℂ) * Complex.I = ((t * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, mul_one]
              have h1 : |max (0 : ℝ) (1 - |t| / T)| ≤ 1 := by
                rw [abs_of_nonneg (le_max_left _ _)]
                exact max_le (by norm_num) (sub_le_self 1 (by positivity))
              nlinarith [abs_nonneg (max (0 : ℝ) (1 - |t| / T)), norm_charFun_le_one (μ := μ) (-t),
                norm_nonneg (charFun μ (-t))]
          have hi2 : IntegrableOn (fun t : ℝ => ((max (0 : ℝ) (1 - |t| / T) : ℝ) : ℂ) *
              Complex.exp (t * u * Complex.I) * charFun ν (-t)) (Set.Ioo (-T) T) := by
            refine Integrable.of_bound ?_ 1 (ae_of_all _ fun t => ?_)
            · exact ((by fun_prop : Continuous _).measurable.mul
                (measurable_charFun.comp measurable_neg)).aestronglyMeasurable
            · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                show (t : ℂ) * (u : ℂ) * Complex.I = ((t * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, mul_one]
              have h1 : |max (0 : ℝ) (1 - |t| / T)| ≤ 1 := by
                rw [abs_of_nonneg (le_max_left _ _)]
                exact max_le (by norm_num) (sub_le_self 1 (by positivity))
              nlinarith [abs_nonneg (max (0 : ℝ) (1 - |t| / T)), norm_charFun_le_one (μ := ν) (-t),
                norm_nonneg (charFun ν (-t))]
          rw [← integral_sub hi1 hi2]
          refine integral_congr_ae (ae_of_all _ fun t => by ring)
        change (∫ u in Set.Ioc a x, _) = _
        rw [h_sub_int, ← integral_prod _ h_fub2, integral_prod_symm _ h_fub2]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        dsimp only
        have h_eq_u : (fun u : ℝ => ((max (0 : ℝ) (1 - |t| / T) : ℝ) : ℂ) *
            Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I) * (charFun μ (-t) - charFun ν (-t))) =
            fun u : ℝ => (((max (0 : ℝ) (1 - |t| / T) : ℝ) : ℂ) * (charFun μ (-t) - charFun ν (-t))) *
              Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I) := funext fun u => by ring
        rw [h_eq_u, integral_const_mul]
      -- Bound the norm of h_HT_complex
      have h_norm_int_u : ∀ t : ℝ, t ≠ 0 →
          ‖∫ u in Set.Ioc a x, Complex.exp (t * u * Complex.I)‖ ≤ 2 / |t| := by
        intro t ht
        rw [← intervalIntegral.integral_of_le hax.le]
        have h_deriv : ∀ u ∈ Set.uIcc a x, HasDerivAt (fun s : ℝ =>
            Complex.exp (t * s * Complex.I) / ((t : ℂ) * Complex.I))
            (Complex.exp (t * u * Complex.I)) u := by
          intro u _
          have h1 : HasDerivAt (fun s : ℝ => (t : ℂ) * (s : ℂ) * Complex.I) ((t : ℂ) * Complex.I) u := by
            have := ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (t : ℂ)).mul_const Complex.I
            simpa [mul_one, mul_assoc] using this
          have h2 := h1.cexp.div_const ((t : ℂ) * Complex.I)
          convert h2 using 1
          have htI : (t : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
          field_simp [htI]
        have hc : Continuous (fun s : ℝ => Complex.exp (t * s * Complex.I)) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv (hc.intervalIntegrable a x)]
        rw [← sub_div, norm_div]
        have h_num : ‖Complex.exp (t * x * Complex.I) - Complex.exp (t * a * Complex.I)‖ ≤ 2 := by
          calc ‖Complex.exp (t * x * Complex.I) - Complex.exp (t * a * Complex.I)‖
            _ ≤ ‖Complex.exp (t * x * Complex.I)‖ + ‖Complex.exp (t * a * Complex.I)‖ := norm_sub_le _ _
            _ = 1 + 1 := by
                rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  show (t : ℂ) * (a : ℂ) * Complex.I = ((t * a : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
            _ = 2 := by norm_num
        have h_den : ‖(t : ℂ) * Complex.I‖ = |t| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        rw [h_den]
        exact div_le_div_of_nonneg_right h_num (abs_nonneg t)
      have h_real_norm : |H_T x - H_T a| = ‖((H_T x - H_T a : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [h_real_norm, h_HT_complex, norm_mul]
      have h_pref : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
        rw [one_div, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity), one_div]
      rw [h_pref]
      have h_int_bound : ‖∫ t in Set.Ioo (-T) T, ((max (0 : ℝ) (1 - |t| / T) : ℝ) : ℂ) *
            (charFun μ (-t) - charFun ν (-t)) *
            (∫ u in Set.Ioc a x, Complex.exp (t * u * Complex.I))‖ ≤
          ∫ t in Set.Ioo (-T) T, 2 * (‖charFun μ t - charFun ν t‖ / |t|) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (hInt.const_mul 2) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
        by_cases ht : t = 0
        · subst ht; simp
        · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h_max_le : |max (0 : ℝ) (1 - |t| / T)| ≤ 1 := by
            rw [abs_of_nonneg (le_max_left _ _)]
            exact max_le (by norm_num) (sub_le_self 1 (by positivity))
          have h_conj : ‖charFun μ (-t) - charFun ν (-t)‖ = ‖charFun μ t - charFun ν t‖ := by
            rw [charFun_neg, charFun_neg, ← map_sub, RCLike.norm_conj]
          rw [h_conj]
          calc |max (0 : ℝ) (1 - |t| / T)| * ‖charFun μ t - charFun ν t‖ *
                ‖∫ u in Set.Ioc a x, Complex.exp (t * u * Complex.I)‖
            _ ≤ 1 * ‖charFun μ t - charFun ν t‖ * (2 / |t|) := by
                gcongr
                exact h_norm_int_u t ht
            _ = 2 * (‖charFun μ t - charFun ν t‖ / |t|) := by ring
      calc (1 / (2 * Real.pi)) * ‖∫ t in Set.Ioo (-T) T, _‖
        _ ≤ (1 / (2 * Real.pi)) * ∫ t in Set.Ioo (-T) T, 2 * (‖charFun μ t - charFun ν t‖ / |t|) :=
            mul_le_mul_of_nonneg_left h_int_bound (by positivity)
        _ = M := by
            rw [integral_const_mul]
            dsimp [M]; ring
    -- Let a -> -infty
    intro x
    have h_tend_a : Tendsto H_T atBot (𝓝 0) := by
      have h_lim : ∀ y : ℝ, Tendsto (fun a : ℝ => H (a - y) * fejerKernel T y) atBot (𝓝 0) := by
        intro y
        have h_sub_atBot : Tendsto (fun a : ℝ => a - y) atBot atBot :=
          Filter.tendsto_atBot.mpr fun b => Filter.eventually_atBot.mpr ⟨b + y, fun a ha => by linarith⟩
        have h_H_lim : Tendsto (fun a : ℝ => H (a - y)) atBot (𝓝 0) := by
          have := (tendsto_cdf_atBot (μ := μ)).sub (tendsto_cdf_atBot (μ := ν))
          rw [sub_zero] at this
          exact this.comp h_sub_atBot
        simpa using h_H_lim.mul_const (fejerKernel T y)
      simpa only [integral_zero] using
        tendsto_integral_filter_of_dominated_convergence (fejerKernel T)
          (Eventually.of_forall fun a => (hHT_int a).aestronglyMeasurable)
          (Eventually.of_forall fun a => ae_of_all _ fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fejerKernel_nonneg hT.le y)]
            exact mul_le_of_le_one_left (fejerKernel_nonneg hT.le y) (hH_bound _))
          (integrable_fejerKernel hT)
          (ae_of_all _ h_lim)
    have h_tend_norm : Tendsto (fun a : ℝ => |H_T x - H_T a|) atBot (𝓝 |H_T x|) := by
      have := (tendsto_const_nhds (x := H_T x)).sub h_tend_a
      rw [sub_zero] at this
      exact this.abs
    exact le_of_tendsto h_tend_norm (eventually_atBot.mpr ⟨x - 1, fun a ha =>
      h_diff_bound a x (by linarith)⟩)
  -- Step 2: De-smoothing
  let Δ : ℝ := ⨆ y : ℝ, |H y|
  have hΔ_bdd : BddAbove (Set.range fun y : ℝ => |H y|) := ⟨1, fun _ ⟨y, hy⟩ => hy ▸ hH_bound y⟩
  have hΔ_nonneg : 0 ≤ Δ := le_ciSup_of_le hΔ_bdd 0 (abs_nonneg _)
  have h_le_Δ : ∀ y : ℝ, |H y| ≤ Δ := fun y => le_ciSup hΔ_bdd y
  have hΔ_bound : Δ ≤ 2 * M + 24 * L / (Real.pi * T) := by
    by_cases hΔ0 : Δ = 0
    · rw [hΔ0]; positivity
    have hΔ_pos : 0 < Δ := lt_of_le_of_ne hΔ_nonneg (Ne.symm hΔ0)
    -- For every η with 0 < η < Δ, prove M >= η / 2 - (η / 2 + Δ) * (8 L / (π T η))
    have h_eta_bound : ∀ η : ℝ, 0 < η → η < Δ →
        M ≥ η / 2 - (η / 2 + Δ) * (8 * L / (Real.pi * T * η)) := by
      intro η hη_pos hη_lt
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, η < |H x₀| := exists_lt_of_lt_ciSup hη_lt
      let δ : ℝ := η / (2 * L)
      have hδ_pos : 0 < δ := by positivity
      have hτ : ∫ y in (Set.Icc (-δ) δ)ᶜ, fejerKernel T y ≤ 8 * L / (Real.pi * T * η) := by
        calc ∫ y in (Set.Icc (-δ) δ)ᶜ, fejerKernel T y
          _ ≤ 4 / (Real.pi * T * δ) := fejerKernel_tail_le hT hδ_pos
          _ = 8 * L / (Real.pi * T * η) := by dsimp [δ]; field_simp [hT.ne', hL.ne', hη_pos.ne', Real.pi_ne_zero]; ring
      have h_in_int : ∫ y in Set.Icc (-δ) δ, fejerKernel T y =
          1 - ∫ y in (Set.Icc (-δ) δ)ᶜ, fejerKernel T y := by
        have h_sum := integral_add_compl (s := Set.Icc (-δ) δ) (f := fejerKernel T)
          measurableSet_Icc (integrable_fejerKernel hT)
        rw [integral_fejerKernel_eq_one hT] at h_sum
        linarith
      have h_tail_nonneg : 0 ≤ ∫ y in (Set.Icc (-δ) δ)ᶜ, fejerKernel T y :=
        setIntegral_nonneg measurableSet_Icc.compl fun y _ => fejerKernel_nonneg hT.le y
      have h_in_nonneg : 0 ≤ ∫ y in Set.Icc (-δ) δ, fejerKernel T y :=
        setIntegral_nonneg measurableSet_Icc fun y _ => fejerKernel_nonneg hT.le y
      rcases le_or_gt 0 (H x₀) with h_sign | h_sign
      · -- Case H x₀ >= η
        have hHx₀ : η ≤ H x₀ := le_of_lt (by rwa [abs_of_nonneg h_sign] at hx₀)
        let x : ℝ := x₀ + δ
        have h_pw : ∀ y ∈ Set.Icc (-δ) δ, η / 2 + L * y ≤ H (x - y) := by
          intro y hy
          have hy_le : x₀ ≤ x - y := by dsimp [x]; linarith [hy.2]
          have hμ_mono : cdf μ x₀ ≤ cdf μ (x - y) := (cdf μ).mono hy_le
          have hν_lip : cdf ν (x - y) - cdf ν x₀ ≤ L * (δ - y) := by
            have := (abs_le.mp (hLip (x - y) x₀)).2
            rwa [show x - y - x₀ = δ - y by dsimp [x]; ring,
              abs_of_nonneg (by linarith [hy.2] : 0 ≤ δ - y)] at this
          have hLδ : L * δ = η / 2 := by dsimp [δ]; field_simp [hL.ne']
          dsimp [H] at hHx₀ ⊢
          linarith
        have h_split : H_T x = (∫ y in Set.Icc (-δ) δ, H (x - y) * fejerKernel T y) +
            (∫ y in (Set.Icc (-δ) δ)ᶜ, H (x - y) * fejerKernel T y) :=
          (integral_add_compl measurableSet_Icc (hHT_int x)).symm
        have h_in_lb : (η / 2) * ∫ y in Set.Icc (-δ) δ, fejerKernel T y ≤
            ∫ y in Set.Icc (-δ) δ, H (x - y) * fejerKernel T y := by
          have h_int_lin : IntegrableOn (fun y : ℝ => (η / 2 + L * y) * fejerKernel T y) (Set.Icc (-δ) δ) :=
            ((continuous_const.add (continuous_const.mul continuous_id)).mul
              (continuous_fejerKernel T)).continuousOn.integrableOn_Icc
          have h_mono : ∫ y in Set.Icc (-δ) δ, (η / 2 + L * y) * fejerKernel T y ≤
              ∫ y in Set.Icc (-δ) δ, H (x - y) * fejerKernel T y := by
            refine setIntegral_mono_on h_int_lin (hHT_int x).integrableOn measurableSet_Icc fun y hy => ?_
            exact mul_le_mul_of_nonneg_right (h_pw y hy) (fejerKernel_nonneg hT.le y)
          have h_eq_lin : ∫ y in Set.Icc (-δ) δ, (η / 2 + L * y) * fejerKernel T y =
              (η / 2) * ∫ y in Set.Icc (-δ) δ, fejerKernel T y := by
            have hi1 : IntegrableOn (fun y : ℝ => (η / 2) * fejerKernel T y) (Set.Icc (-δ) δ) :=
              (integrable_fejerKernel hT).integrableOn.const_mul _
            have hi2 : IntegrableOn (fun y : ℝ => L * (y * fejerKernel T y)) (Set.Icc (-δ) δ) :=
              ((continuous_const.mul (continuous_id.mul (continuous_fejerKernel T))).continuousOn).integrableOn_Icc
            have h_add : (fun y : ℝ => (η / 2 + L * y) * fejerKernel T y) =
                fun y => (η / 2) * fejerKernel T y + L * (y * fejerKernel T y) := funext fun y => by ring
            rw [h_add, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
              integral_odd_fejerKernel hT hδ_pos.le, mul_zero, add_zero]
          linarith
        have h_out_lb : -Δ * ∫ y in (Set.Icc (-δ) δ)ᶜ, fejerKernel T y ≤
            ∫ y in (Set.Icc (-δ) δ)ᶜ, H (x - y) * fejerKernel T y := by
          have h_mono : ∫ y in (Set.Icc (-δ) δ)ᶜ, (-Δ) * fejerKernel T y ≤
              ∫ y in (Set.Icc (-δ) δ)ᶜ, H (x - y) * fejerKernel T y := by
            refine setIntegral_mono_on ((integrable_fejerKernel hT).integrableOn.const_mul _)
              (hHT_int x).integrableOn measurableSet_Icc.compl fun y _ => ?_
            refine mul_le_mul_of_nonneg_right ?_ (fejerKernel_nonneg hT.le y)
            exact (abs_le.mp (h_le_Δ (x - y))).1
          rwa [integral_const_mul] at h_mono
        have h_HT_lb : η / 2 - (η / 2 + Δ) * ∫ y in (Set.Icc (-δ) δ)ᶜ, fejerKernel T y ≤ H_T x := by
          have h_mul : (η / 2) * ∫ y in Set.Icc (-δ) δ, fejerKernel T y =
              η / 2 - (η / 2) * ∫ y in (Set.Icc (-δ) δ)ᶜ, fejerKernel T y := by
            rw [h_in_int]; ring
          linarith [h_split, h_in_lb, h_out_lb, h_mul]
        have h_M_ge : H_T x ≤ M := (abs_le.mp (hHT_bound x)).2
        have h_prod_le : (η / 2 + Δ) * ∫ y in (Set.Icc (-δ) δ)ᶜ, fejerKernel T y ≤
            (η / 2 + Δ) * (8 * L / (Real.pi * T * η)) :=
          mul_le_mul_of_nonneg_left hτ (by positivity)
        linarith
      · -- Case H x₀ <= -η
        have hHx₀ : H x₀ ≤ -η := by
          have := hx₀
          rw [abs_of_neg h_sign] at this
          linarith
        let x : ℝ := x₀ - δ
        have h_pw : ∀ y ∈ Set.Icc (-δ) δ, H (x - y) ≤ -η / 2 + L * y := by
          intro y hy
          have hy_le : x - y ≤ x₀ := by dsimp [x]; linarith [hy.1]
          have hμ_mono : cdf μ (x - y) ≤ cdf μ x₀ := (cdf μ).mono hy_le
          have hν_lip : cdf ν x₀ - cdf ν (x - y) ≤ L * (δ + y) := by
            have := (abs_le.mp (hLip x₀ (x - y))).2
            rwa [show x₀ - (x - y) = δ + y by dsimp [x]; ring,
              abs_of_nonneg (by linarith [hy.1] : 0 ≤ δ + y)] at this
          have hLδ : L * δ = η / 2 := by dsimp [δ]; field_simp [hL.ne']
          dsimp [H] at hHx₀ ⊢
          linarith
        have h_split : H_T x = (∫ y in Set.Icc (-δ) δ, H (x - y) * fejerKernel T y) +
            (∫ y in (Set.Icc (-δ) δ)ᶜ, H (x - y) * fejerKernel T y) :=
          (integral_add_compl measurableSet_Icc (hHT_int x)).symm
        have h_in_ub : ∫ y in Set.Icc (-δ) δ, H (x - y) * fejerKernel T y ≤
            (-η / 2) * ∫ y in Set.Icc (-δ) δ, fejerKernel T y := by
          have h_int_lin : IntegrableOn (fun y : ℝ => (-η / 2 + L * y) * fejerKernel T y) (Set.Icc (-δ) δ) :=
            ((continuous_const.add (continuous_const.mul continuous_id)).mul
              (continuous_fejerKernel T)).continuousOn.integrableOn_Icc
          have h_mono : ∫ y in Set.Icc (-δ) δ, H (x - y) * fejerKernel T y ≤
              ∫ y in Set.Icc (-δ) δ, (-η / 2 + L * y) * fejerKernel T y := by
            refine setIntegral_mono_on (hHT_int x).integrableOn h_int_lin measurableSet_Icc fun y hy => ?_
            exact mul_le_mul_of_nonneg_right (h_pw y hy) (fejerKernel_nonneg hT.le y)
          have h_eq_lin : ∫ y in Set.Icc (-δ) δ, (-η / 2 + L * y) * fejerKernel T y =
              (-η / 2) * ∫ y in Set.Icc (-δ) δ, fejerKernel T y := by
            have hi1 : IntegrableOn (fun y : ℝ => (-η / 2) * fejerKernel T y) (Set.Icc (-δ) δ) :=
              (integrable_fejerKernel hT).integrableOn.const_mul _
            have hi2 : IntegrableOn (fun y : ℝ => L * (y * fejerKernel T y)) (Set.Icc (-δ) δ) :=
              ((continuous_const.mul (continuous_id.mul (continuous_fejerKernel T))).continuousOn).integrableOn_Icc
            have h_add : (fun y : ℝ => (-η / 2 + L * y) * fejerKernel T y) =
                fun y => (-η / 2) * fejerKernel T y + L * (y * fejerKernel T y) := funext fun y => by ring
            rw [h_add, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
              integral_odd_fejerKernel hT hδ_pos.le, mul_zero, add_zero]
          linarith
        have h_out_ub : ∫ y in (Set.Icc (-δ) δ)ᶜ, H (x - y) * fejerKernel T y ≤
            Δ * ∫ y in (Set.Icc (-δ) δ)ᶜ, fejerKernel T y := by
          have h_mono : ∫ y in (Set.Icc (-δ) δ)ᶜ, H (x - y) * fejerKernel T y ≤
              ∫ y in (Set.Icc (-δ) δ)ᶜ, Δ * fejerKernel T y := by
            refine setIntegral_mono_on (hHT_int x).integrableOn
              ((integrable_fejerKernel hT).integrableOn.const_mul _) measurableSet_Icc.compl fun y _ => ?_
            refine mul_le_mul_of_nonneg_right ?_ (fejerKernel_nonneg hT.le y)
            exact (abs_le.mp (h_le_Δ (x - y))).2
          rwa [integral_const_mul] at h_mono
        have h_HT_ub : H_T x ≤ -η / 2 + (η / 2 + Δ) * ∫ y in (Set.Icc (-δ) δ)ᶜ, fejerKernel T y := by
          have h_mul : (-η / 2) * ∫ y in Set.Icc (-δ) δ, fejerKernel T y =
              -η / 2 + (η / 2) * ∫ y in (Set.Icc (-δ) δ)ᶜ, fejerKernel T y := by
            rw [h_in_int]; ring
          linarith [h_split, h_in_ub, h_out_ub, h_mul]
        have h_M_ge : -M ≤ H_T x := (abs_le.mp (hHT_bound x)).1
        have h_prod_le : (η / 2 + Δ) * ∫ y in (Set.Icc (-δ) δ)ᶜ, fejerKernel T y ≤
            (η / 2 + Δ) * (8 * L / (Real.pi * T * η)) :=
          mul_le_mul_of_nonneg_left hτ (by positivity)
        linarith
    -- Take η -> Δ⁻
    have h_tend_lhs : Tendsto (fun η : ℝ => η / 2 - (η / 2 + Δ) * (8 * L / (Real.pi * T * η)))
        (𝓝[<] Δ) (𝓝 (Δ / 2 - (Δ / 2 + Δ) * (8 * L / (Real.pi * T * Δ)))) := by
      refine (tendsto_nhdsWithin_of_tendsto_nhds ?_).sub ?_
      · exact (continuous_id.div_const 2).continuousAt
      · refine ((tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.div_const 2).add continuous_const).continuousAt)).mul ?_
        refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        exact (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
          (by positivity : Real.pi * T * Δ ≠ 0))
    have h_lim_le : Δ / 2 - (Δ / 2 + Δ) * (8 * L / (Real.pi * T * Δ)) ≤ M := by
      refine le_of_tendsto h_tend_lhs ?_
      filter_upwards [Ioo_mem_nhdsLT hΔ_pos] with η hη
      exact h_eta_bound η hη.1 hη.2
    have h_simp : (Δ / 2 + Δ) * (8 * L / (Real.pi * T * Δ)) = 12 * L / (Real.pi * T) := by
      field_simp [hΔ_pos.ne', hT.ne', Real.pi_ne_zero]; ring
    rw [h_simp] at h_lim_le
    have h_div : 2 * (12 * L / (Real.pi * T)) = 24 * L / (Real.pi * T) := by ring
    linarith [h_lim_le, h_div]
  intro x
  calc |cdf μ x - cdf ν x|
    _ ≤ Δ := h_le_Δ x
    _ ≤ 2 * M + 24 * L / (Real.pi * T) := hΔ_bound
    _ = (2 / Real.pi) * (∫ t in Set.Ioo (-T) T, ‖charFun μ t - charFun ν t‖ / |t|) +
          24 * L / (Real.pi * T) := by dsimp [M]; ring

/-! ### Section 4: Berry-Esseen theorem -/

private lemma lipschitz_cdf_gaussianReal (x y : ℝ) :
    |cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) y| ≤ (1 / √(2 * Real.pi)) * |x - y| := by
  wlog hxy : x ≤ y
  · rw [abs_sub_comm (cdf (gaussianReal 0 1) x), abs_sub_comm x y]
    exact this y x (le_of_not_ge hxy)
  rw [cdf_eq_real, cdf_eq_real, Measure.real_def, Measure.real_def]
  have h_sdiff : Set.Iic y \ Set.Iic x = Set.Ioc x y := by ext z; simp
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (Set.Iic_subset_Iic.mpr hxy))))]
  rw [← ENNReal.toReal_sub_of_le (measure_mono (Set.Iic_subset_Iic.mpr hxy)) (measure_ne_top _ _),
    ← measure_sdiff (Set.Iic_subset_Iic.mpr hxy) measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _),
    h_sdiff]
  rw [gaussianReal_of_var_ne_zero (0 : ℝ) (by norm_num : (1 : ℝ≥0) ≠ 0), gaussianPDF_def,
    withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).integrableOn
      (ae_of_all _ fun _ => gaussianPDFReal_nonneg _ _ _),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ => gaussianPDFReal_nonneg _ _ _)]
  have h_bound : ∫ z in Set.Ioc x y, gaussianPDFReal 0 1 z ≤ ∫ _z in Set.Ioc x y, (1 / √(2 * Real.pi)) := by
    refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun z _ => ?_
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, one_div]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg z)) (by norm_num)
  refine h_bound.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hxy), abs_sub_comm x y,
    abs_of_nonneg (sub_nonneg.mpr hxy), mul_comm]

private lemma norm_pow_sub_pow_le {z w : ℂ} (n : ℕ) {M : ℝ} (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ‖z ^ n - w ^ n‖ ≤ n * M ^ (n - 1) * ‖z - w‖ := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) hz
  induction n with
  | zero => simp
  | succ k ih =>
    have h_eq : z ^ (k + 1) - w ^ (k + 1) = z ^ k * (z - w) + (z ^ k - w ^ k) * w := by ring
    rw [h_eq]
    calc ‖z ^ k * (z - w) + (z ^ k - w ^ k) * w‖
      _ ≤ ‖z ^ k * (z - w)‖ + ‖(z ^ k - w ^ k) * w‖ := norm_add_le _ _
      _ = ‖z‖ ^ k * ‖z - w‖ + ‖z ^ k - w ^ k‖ * ‖w‖ := by rw [norm_mul, norm_mul, norm_pow]
      _ ≤ M ^ k * ‖z - w‖ + (k * M ^ (k - 1) * ‖z - w‖) * M := by
          gcongr
      _ = M ^ k * ‖z - w‖ + k * (M ^ (k - 1) * M) * ‖z - w‖ := by ring
      _ = (↑(k + 1) * M ^ k * ‖z - w‖) := by
          rcases eq_or_ne k 0 with rfl | hk
          · simp
          · have : M ^ (k - 1) * M = M ^ k := by
              conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            rw [this]
            push_cast
            ring

private lemma real_exp_neg_sub_linear {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - (1 - u)| ≤ u ^ 2 / 2 := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h2 : Real.exp (-u) - (1 - u) ≤ u ^ 2 / 2 := by
    have h_int : Real.exp (-u) - (1 - u) = ∫ s in (0 : ℝ)..u, (1 - Real.exp (-s)) := by
      have h_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) u, HasDerivAt (fun t : ℝ => Real.exp (-t) - (1 - t))
          (1 - Real.exp (-s)) s := by
        intro s _
        have hd1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-s)) s := by
          simpa using (hasDerivAt_neg s).exp
        have hd2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) s :=
          (hasDerivAt_id s).const_sub (1 : ℝ)
        convert hd1.sub hd2 using 1; ring
      have hc : Continuous (fun s : ℝ => 1 - Real.exp (-s)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv (hc.intervalIntegrable 0 u)]
      simp
    rw [h_int]
    have h_le : ∀ s ∈ Set.Icc (0 : ℝ) u, 1 - Real.exp (-s) ≤ s := by
      intro s _
      linarith [Real.add_one_le_exp (-s)]
    calc ∫ s in (0 : ℝ)..u, (1 - Real.exp (-s))
      _ ≤ ∫ s in (0 : ℝ)..u, s := by
          refine intervalIntegral.integral_mono_on hu
            ((by fun_prop : Continuous _).intervalIntegrable 0 u)
            (continuous_id.intervalIntegrable 0 u) fun s hs => ?_
          exact h_le s hs
      _ = u ^ 2 / 2 := by rw [integral_id]; simp
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  exact h2

/-- **Berry-Esseen theorem**: there exists a universal constant `C > 0` such that for any
sequence of i.i.d. mean-zero real random variables `X : ℕ → Ω → ℝ` with finite variance `σ^2 > 0`
and finite third absolute moment `ρ = E[|X_0|^3] < ∞`, and any `n ≥ 1` and `x ∈ ℝ`,
`|P((σ √n)⁻¹ ∑_{k<n} X_k ≤ x) - Φ(x)| ≤ C * ρ / (σ^3 √n)`. -/
theorem berry_esseen :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (X : ℕ → Ω → ℝ) (σ : ℝ), 0 < σ →
        iIndepFun X P → (∀ i : ℕ, IdentDistrib (X i) (X 0) P P) →
        (∫ ω, X 0 ω ∂P = 0) → (∫ ω, (X 0 ω) ^ 2 ∂P = σ ^ 2) →
        Integrable (fun ω => |X 0 ω| ^ 3) P →
        ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
          |cdf (P.map (fun ω => (σ * √n)⁻¹ * ∑ k ∈ Finset.range n, X k ω)) x -
              cdf (gaussianReal 0 1) x| ≤
            C * (∫ ω, |X 0 ω| ^ 3 ∂P) / (σ ^ 3 * √n) := by
  let g_int : ℝ → ℝ := fun t => (t ^ 2 / 6 + |t| ^ 3 / 8) * Real.exp (-t ^ 2 / 4)
  have hg_int_integrable : Integrable g_int := by
    have h2 : Integrable (fun t : ℝ => |t| ^ 2 * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) := by
      have h2' := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by norm_num) (s := (2 : ℝ)) (by norm_num)
      refine h2'.congr (ae_of_all _ fun t => ?_)
      simp [Real.rpow_ofNat, sq_abs]
    have h3 : Integrable (fun t : ℝ => |t| ^ 3 * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) := by
      have h0 : Integrable (fun t : ℝ => Real.exp (-(1 / 4 : ℝ) * t ^ 2)) :=
        integrable_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by norm_num)
      have h4 : Integrable (fun t : ℝ => t ^ 4 * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) := by
        have h4' := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by norm_num) (s := (4 : ℝ)) (by norm_num)
        refine h4'.congr (ae_of_all _ fun t => ?_)
        simp [Real.rpow_ofNat]
      refine Integrable.mono' (h0.add h4) (by fun_prop) (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (abs_nonneg _) _),
        abs_of_pos (Real.exp_pos _)]
      dsimp only [Pi.add_apply]
      have h_pow : |t| ^ 3 ≤ 1 + t ^ 4 := by
        have h4eq : t ^ 4 = |t| ^ 4 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ← sq_abs t]; ring
        rw [h4eq]
        nlinarith [sq_nonneg (|t| - 1), sq_nonneg |t|, abs_nonneg t]
      calc |t| ^ 3 * Real.exp (-(1 / 4 : ℝ) * t ^ 2)
        _ ≤ (1 + t ^ 4) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) :=
            mul_le_mul_of_nonneg_right h_pow (Real.exp_pos _).le
        _ = Real.exp (-(1 / 4 : ℝ) * t ^ 2) + t ^ 4 * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by ring
    have h_eq : g_int = fun t => (1 / 6 : ℝ) * (|t| ^ 2 * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) +
        (1 / 8 : ℝ) * (|t| ^ 3 * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) := by
      ext t
      dsimp [g_int]
      rw [show (-t ^ 2 / 4 : ℝ) = -(1 / 4 : ℝ) * t ^ 2 by ring, ← sq_abs t]
      ring
    rw [h_eq]
    exact (h2.const_mul _).add (h3.const_mul _)
  let I₀ : ℝ := ∫ t : ℝ, g_int t
  have hI₀_nonneg : 0 ≤ I₀ := integral_nonneg fun t => by dsimp [g_int]; positivity
  let C : ℝ := (4 / Real.pi) * I₀ + 96 / (Real.pi * √(2 * Real.pi))
  have hC_pos : 0 < C := by
    dsimp [C]
    have : 0 < 96 / (Real.pi * √(2 * Real.pi)) := by positivity
    linarith [mul_nonneg (by positivity : 0 ≤ 4 / Real.pi) hI₀_nonneg]
  refine ⟨C, hC_pos, ?_⟩
  intro Ω _ P _ X σ hσ hindep hident hmean hvar h3 n hn x
  let ρ : ℝ := ∫ ω, |X 0 ω| ^ 3 ∂P
  have hρ_ge : σ ^ 3 ≤ ρ := by
    have h_pw : ∀ ω : Ω, 3 * σ * (X 0 ω) ^ 2 ≤ 2 * |X 0 ω| ^ 3 + σ ^ 3 := by
      intro ω
      have h_id : 2 * |X 0 ω| ^ 3 + σ ^ 3 - 3 * σ * (X 0 ω) ^ 2 =
          (|X 0 ω| - σ) ^ 2 * (2 * |X 0 ω| + σ) := by
        rw [← sq_abs (X 0 ω)]; ring
      have h_nonneg : 0 ≤ (|X 0 ω| - σ) ^ 2 * (2 * |X 0 ω| + σ) :=
        mul_nonneg (sq_nonneg _) (by positivity)
      linarith
    have h2_int : Integrable (fun ω => (X 0 ω) ^ 2) P := by
      refine Integrable.mono' ((integrable_const (1 : ℝ)).add h3)
        (((hident 0).aemeasurable_fst.pow_const 2).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]
      rw [← sq_abs (X 0 ω)]
      nlinarith [sq_nonneg (|X 0 ω| - 1), abs_nonneg (X 0 ω)]
    have h_int_mono : ∫ ω, 3 * σ * (X 0 ω) ^ 2 ∂P ≤ ∫ ω, (2 * |X 0 ω| ^ 3 + σ ^ 3) ∂P :=
      integral_mono (h2_int.const_mul _) ((h3.const_mul 2).add (integrable_const _)) h_pw
    rw [integral_const_mul, hvar, integral_add (h3.const_mul 2) (integrable_const _),
      integral_const_mul, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_mul] at h_int_mono
    dsimp [ρ]
    linarith
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_ge
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < √n := Real.sqrt_pos.mpr hn_pos
  have h_one_le_sn : (1 : ℝ) ≤ √n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
  let μ : Measure ℝ := P.map (X 0)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    dsimp [μ]
    rw [Measure.map_apply_of_aemeasurable (hident 0).aemeasurable_fst MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hμ_mean : ∫ y : ℝ, y ∂μ = 0 := by
    dsimp [μ]
    change ∫ y : ℝ, id y ∂(P.map (X 0)) = 0
    rw [integral_map (hident 0).aemeasurable_fst measurable_id.aestronglyMeasurable]
    exact hmean
  have hμ_var : ∫ y : ℝ, y ^ 2 ∂μ = σ ^ 2 := by
    dsimp [μ]
    rw [integral_map (hident 0).aemeasurable_fst (continuous_pow 2).aestronglyMeasurable]
    exact hvar
  have hμ_3_int : Integrable (fun y : ℝ => |y| ^ 3) μ :=
    (integrable_map_measure (continuous_abs.pow 3).aestronglyMeasurable
      (hident 0).aemeasurable_fst).mpr h3
  have hμ_3 : ∫ y : ℝ, |y| ^ 3 ∂μ = ρ := by
    dsimp [μ]
    exact integral_map (hident 0).aemeasurable_fst (by fun_prop)
  let S_n : Ω → ℝ := fun ω => (σ * √n)⁻¹ * ∑ k ∈ Finset.range n, X k ω
  let μ_n : Measure ℝ := P.map S_n
  have hS_meas : AEMeasurable S_n P :=
    (Finset.aemeasurable_fun_sum _ fun _ _ => (hident _).aemeasurable_fst).const_mul _
  have hμn_prob : IsProbabilityMeasure μ_n := ⟨by
    dsimp [μ_n]
    rw [Measure.map_apply_of_aemeasurable hS_meas MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have h_cf_n : ∀ t : ℝ, charFun μ_n t = (charFun μ (t / (σ * √n))) ^ n := by
    intro t
    have h_sum_meas : AEMeasurable (fun ω => ∑ k ∈ Finset.range n, X k ω) P :=
      Finset.aemeasurable_fun_sum _ fun _ _ => (hident _).aemeasurable_fst
    dsimp [μ_n, S_n, μ]
    rw [charFun_map_mul_comp h_sum_meas,
      (hindep.restrict _).charFun_map_fun_finsetSum_eq_prod (fun _ _ => (hident _).aemeasurable_fst)]
    simp [fun i => (hident i).map_eq, div_eq_inv_mul]
  let T : ℝ := σ ^ 3 * √n / (4 * ρ)
  have hT_pos : 0 < T := by positivity
  have h_cf_bound : ∀ t ∈ Set.Ioo (-T) T,
      ‖charFun μ_n t - charFun (gaussianReal 0 1) t‖ ≤
        2 * (ρ / (σ ^ 3 * √n)) * (|t| ^ 3 / 6 + t ^ 4 / 8) * Real.exp (-t ^ 2 / 4) := by
    intro t ht
    have ht_abs : |t| < T := abs_lt.mpr ht
    let s : ℝ := t / (σ * √n)
    have h_gauss : charFun (gaussianReal 0 1) t = (Complex.exp (-(t ^ 2 / (2 * n) : ℝ) : ℝ)) ^ n := by
      rw [charFun_gaussianReal, ← Complex.exp_natCast_mul]
      congr 1
      simp only [Complex.ofReal_zero, NNReal.coe_one]
      push_cast
      field_simp [hn_pos.ne']
      ring
    rw [h_cf_n t, h_gauss]
    have hs_sq : σ ^ 2 * s ^ 2 = t ^ 2 / n := by
      dsimp [s]; field_simp [hσ.ne', hsn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]
    have ht2_le : t ^ 2 / n ≤ 1 / 16 := by
      have hT_le : T ≤ √n / 4 := by
        dsimp [T]
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
        nlinarith [hρ_ge]
      have ht_le_sn : |t| ≤ √n / 4 := ht_abs.le.trans hT_le
      calc t ^ 2 / n = (|t| / √n) ^ 2 := by
            rw [div_pow, sq_abs, Real.sq_sqrt hn_pos.le]
        _ ≤ (1 / 4 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ hsn_pos]; linarith) 2
        _ = 1 / 16 := by norm_num
    have h_taylor : ‖charFun μ s - (1 - (σ : ℂ) ^ 2 * (s : ℂ) ^ 2 / 2)‖ ≤ ρ * |s| ^ 3 / 6 := by
      simpa [hμ_3] using norm_charFun_sub_quadratic hμ_mean hμ_var hμ_3_int s
    have hs_sq_c : (σ : ℂ) ^ 2 * (s : ℂ) ^ 2 = ((t ^ 2 / n : ℝ) : ℂ) := by
      exact_mod_cast hs_sq
    have h_exp_taylor : ‖(Complex.exp (-(t ^ 2 / (2 * n) : ℝ) : ℝ)) -
        (1 - (σ : ℂ) ^ 2 * (s : ℂ) ^ 2 / 2)‖ ≤ t ^ 4 / (8 * n ^ 2) := by
      have h_eq_c : (1 - (σ : ℂ) ^ 2 * (s : ℂ) ^ 2 / 2) =
          (((1 - t ^ 2 / (2 * n)) : ℝ) : ℂ) := by
        rw [hs_sq_c]; push_cast; ring
      rw [h_eq_c, ← Complex.ofReal_exp (-(t ^ 2 / (2 * n))),
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h_le := real_exp_neg_sub_linear (by positivity : 0 ≤ t ^ 2 / (2 * n))
      refine h_le.trans_eq ?_
      ring
    have h_z_w_diff : ‖charFun μ s - Complex.exp (-(t ^ 2 / (2 * n) : ℝ) : ℝ)‖ ≤
        ρ * |s| ^ 3 / 6 + t ^ 4 / (8 * n ^ 2) := by
      calc ‖charFun μ s - Complex.exp (-(t ^ 2 / (2 * n) : ℝ) : ℝ)‖
        _ = ‖(charFun μ s - (1 - (σ : ℂ) ^ 2 * (s : ℂ) ^ 2 / 2)) -
              (Complex.exp (-(t ^ 2 / (2 * n) : ℝ) : ℝ) - (1 - (σ : ℂ) ^ 2 * (s : ℂ) ^ 2 / 2))‖ := by
            congr 1; ring
        _ ≤ ‖charFun μ s - (1 - (σ : ℂ) ^ 2 * (s : ℂ) ^ 2 / 2)‖ +
              ‖Complex.exp (-(t ^ 2 / (2 * n) : ℝ) : ℝ) - (1 - (σ : ℂ) ^ 2 * (s : ℂ) ^ 2 / 2)‖ :=
            norm_sub_le _ _
        _ ≤ ρ * |s| ^ 3 / 6 + t ^ 4 / (8 * n ^ 2) := add_le_add h_taylor h_exp_taylor
    have h_rho_s3 : ρ * |s| ^ 3 / 6 ≤ t ^ 2 / (24 * n) := by
      have h_trho : |t| * ρ ≤ σ ^ 3 * √n / 4 := by
        have := mul_lt_mul_of_pos_right ht_abs (by positivity : 0 < 4 * ρ)
        dsimp [T] at this
        rw [div_mul_cancel₀ _ (by positivity)] at this
        linarith
      calc ρ * |s| ^ 3 / 6
        _ = (t ^ 2 / (6 * n)) * (|t| * ρ / (σ ^ 3 * √n)) := by
            dsimp [s]
            rw [abs_div, abs_of_pos (by positivity : 0 < σ * √n), div_pow, mul_pow,
              show (√n) ^ 3 = (√n) ^ 2 * √n by ring, Real.sq_sqrt hn_pos.le, ← sq_abs t]
            field_simp [hσ.ne', hsn_pos.ne', hn_pos.ne']
        _ ≤ (t ^ 2 / (6 * n)) * (1 / 4) := by
            exact mul_le_mul_of_nonneg_left
              (by rw [div_le_iff₀ (by positivity)]; linarith) (by positivity)
        _ = t ^ 2 / (24 * n) := by ring
    have h_z_norm : ‖charFun μ s‖ ≤ Real.exp (-t ^ 2 / (4 * n)) := by
      have h_lin_nonneg : 0 ≤ 1 - t ^ 2 / (2 * n) := by
        have : t ^ 2 / (2 * n) = (1 / 2) * (t ^ 2 / n) := by ring
        linarith
      have h_lin_norm : ‖1 - (σ : ℂ) ^ 2 * (s : ℂ) ^ 2 / 2‖ = 1 - t ^ 2 / (2 * n) := by
        have h_eq_c : (1 - (σ : ℂ) ^ 2 * (s : ℂ) ^ 2 / 2) = (((1 - t ^ 2 / (2 * n)) : ℝ) : ℂ) := by
          rw [hs_sq_c]; push_cast; ring
        rw [h_eq_c, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h_lin_nonneg]
      have h_alg_exp : 1 - t ^ 2 / (2 * n) + t ^ 2 / (24 * n) ≤ 1 + -t ^ 2 / (4 * n) := by
        have : 0 ≤ t ^ 2 / n := by positivity
        linarith [show t ^ 2 / (2 * n) = (1 / 2) * (t ^ 2 / n) by ring,
          show t ^ 2 / (24 * n) = (1 / 24) * (t ^ 2 / n) by ring,
          show -t ^ 2 / (4 * n) = -(1 / 4) * (t ^ 2 / n) by ring]
      calc ‖charFun μ s‖
        _ ≤ ‖1 - (σ : ℂ) ^ 2 * (s : ℂ) ^ 2 / 2‖ +
              ‖charFun μ s - (1 - (σ : ℂ) ^ 2 * (s : ℂ) ^ 2 / 2)‖ := by
            calc ‖charFun μ s‖ = ‖(1 - (σ : ℂ) ^ 2 * (s : ℂ) ^ 2 / 2) +
                  (charFun μ s - (1 - (σ : ℂ) ^ 2 * (s : ℂ) ^ 2 / 2))‖ := by congr 1; ring
              _ ≤ _ := norm_add_le _ _
        _ ≤ (1 - t ^ 2 / (2 * n)) + ρ * |s| ^ 3 / 6 := by rw [h_lin_norm]; gcongr
        _ ≤ (1 - t ^ 2 / (2 * n)) + t ^ 2 / (24 * n) := by gcongr
        _ ≤ 1 + (-t ^ 2 / (4 * n)) := h_alg_exp
        _ = -t ^ 2 / (4 * n) + 1 := add_comm _ _
        _ ≤ Real.exp (-t ^ 2 / (4 * n)) := Real.add_one_le_exp _
    have h_w_norm : ‖Complex.exp (-(t ^ 2 / (2 * n) : ℝ) : ℝ)‖ ≤ Real.exp (-t ^ 2 / (4 * n)) := by
      rw [← Complex.ofReal_exp (-(t ^ 2 / (2 * n))),
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have : 0 ≤ t ^ 2 / n := by positivity
      linarith [show -(t ^ 2 / (2 * n)) = -(1 / 2) * (t ^ 2 / n) by ring,
        show -t ^ 2 / (4 * n) = -(1 / 4) * (t ^ 2 / n) by ring]
    have h_pow_le := norm_pow_sub_pow_le n h_z_norm h_w_norm
    have h_exp_pow : (Real.exp (-t ^ 2 / (4 * n))) ^ (n - 1) ≤ 2 * Real.exp (-t ^ 2 / 4) := by
      rw [← Real.exp_natCast_mul]
      have h_mul_eq : (↑(n - 1) : ℝ) * (-t ^ 2 / (4 * n)) = -t ^ 2 / 4 + t ^ 2 / (4 * n) := by
        rw [Nat.cast_sub hn, Nat.cast_one]
        field_simp [hn_pos.ne']
        ring
      rw [h_mul_eq, Real.exp_add]
      have h_small : Real.exp (t ^ 2 / (4 * n)) ≤ 2 := by
        have h_le : t ^ 2 / (4 * n) ≤ 1 / 64 := by
          rw [show t ^ 2 / (4 * n) = (1 / 4) * (t ^ 2 / n) by ring]
          linarith
        calc Real.exp (t ^ 2 / (4 * n)) ≤ Real.exp (1 / 64) := Real.exp_le_exp.mpr h_le
          _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by norm_num)
          _ ≤ 2 := by
              have h_exp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
              have : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
                rw [← Real.exp_natCast_mul]; norm_num
              nlinarith [Real.exp_pos (1 / 2)]
      nlinarith [Real.exp_pos (-t ^ 2 / 4)]
    have h_n_diff : (n : ℝ) * (ρ * |s| ^ 3 / 6 + t ^ 4 / (8 * n ^ 2)) ≤
        (ρ / (σ ^ 3 * √n)) * (|t| ^ 3 / 6 + t ^ 4 / 8) := by
      have h1 : (n : ℝ) * (ρ * |s| ^ 3 / 6) = (ρ / (σ ^ 3 * √n)) * (|t| ^ 3 / 6) := by
        dsimp [s]
        rw [abs_div, abs_of_pos (by positivity : 0 < σ * √n), div_pow, mul_pow,
          show (√n) ^ 3 = (√n) ^ 2 * √n by ring, Real.sq_sqrt hn_pos.le]
        field_simp [hσ.ne', hsn_pos.ne', hn_pos.ne']
      have h2 : (n : ℝ) * (t ^ 4 / (8 * n ^ 2)) ≤ (ρ / (σ ^ 3 * √n)) * (t ^ 4 / 8) := by
        have h_one_le : (1 : ℝ) ≤ ρ / σ ^ 3 := by rwa [one_le_div (by positivity)]
        calc (n : ℝ) * (t ^ 4 / (8 * n ^ 2))
          _ = (1 / √n) * (1 / √n) * (t ^ 4 / 8) := by
              field_simp [hn_pos.ne', hsn_pos.ne']
              rw [Real.sq_sqrt hn_pos.le]
              ring
          _ ≤ (ρ / σ ^ 3) * (1 / √n) * (t ^ 4 / 8) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (((div_le_one hsn_pos).mpr h_one_le_sn).trans h_one_le)
                  (by positivity)) (by positivity)
          _ = (ρ / (σ ^ 3 * √n)) * (t ^ 4 / 8) := by ring
      linarith
    calc ‖charFun μ s ^ n - (Complex.exp (-(t ^ 2 / (2 * n) : ℝ) : ℝ)) ^ n‖
      _ ≤ (n : ℝ) * (Real.exp (-t ^ 2 / (4 * n))) ^ (n - 1) *
            ‖charFun μ s - Complex.exp (-(t ^ 2 / (2 * n) : ℝ) : ℝ)‖ := h_pow_le
      _ ≤ (n : ℝ) * (2 * Real.exp (-t ^ 2 / 4)) * (ρ * |s| ^ 3 / 6 + t ^ 4 / (8 * n ^ 2)) := by
          gcongr
      _ = 2 * ((n : ℝ) * (ρ * |s| ^ 3 / 6 + t ^ 4 / (8 * n ^ 2))) * Real.exp (-t ^ 2 / 4) := by ring
      _ ≤ 2 * ((ρ / (σ ^ 3 * √n)) * (|t| ^ 3 / 6 + t ^ 4 / 8)) * Real.exp (-t ^ 2 / 4) := by
          gcongr
      _ = 2 * (ρ / (σ ^ 3 * √n)) * (|t| ^ 3 / 6 + t ^ 4 / 8) * Real.exp (-t ^ 2 / 4) := by ring
  have hInt : IntegrableOn (fun t : ℝ => ‖charFun μ_n t - charFun (gaussianReal 0 1) t‖ / |t|)
      (Set.Ioo (-T) T) := by
    have h_meas : AEStronglyMeasurable
        (fun t : ℝ => ‖charFun μ_n t - charFun (gaussianReal 0 1) t‖ / |t|)
        (volume.restrict (Set.Ioo (-T) T)) := by
      refine Measurable.aestronglyMeasurable ?_
      exact ((measurable_charFun.sub measurable_charFun).norm).div continuous_abs.measurable
    refine Integrable.mono' ((hg_int_integrable.const_mul (2 * (ρ / (σ ^ 3 * √n)))).integrableOn)
      h_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases ht0 : t = 0
    · subst ht0
      simp only [abs_zero, div_zero, charFun_zero, Measure.real_def, measure_univ, ENNReal.toReal_one,
        sub_self, norm_zero]
      dsimp [g_int]; positivity
    · have h_le := h_cf_bound t ht
      calc ‖charFun μ_n t - charFun (gaussianReal 0 1) t‖ / |t|
        _ ≤ (2 * (ρ / (σ ^ 3 * √n)) * (|t| ^ 3 / 6 + t ^ 4 / 8) * Real.exp (-t ^ 2 / 4)) / |t| := by
            gcongr
        _ = 2 * (ρ / (σ ^ 3 * √n)) * g_int t := by
            dsimp [g_int]
            have h4 : t ^ 4 = |t| ^ 4 := by
              calc t ^ 4 = (t ^ 2) ^ 2 := by ring
                _ = (|t| ^ 2) ^ 2 := by rw [sq_abs]
                _ = |t| ^ 4 := by ring
            have h2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
            rw [h4, h2]
            field_simp [abs_ne_zero.mpr ht0]
  have h_es := esseen_smoothing (μ := μ_n) (ν := gaussianReal 0 1) (L := 1 / √(2 * Real.pi))
    (by positivity) lipschitz_cdf_gaussianReal hT_pos hInt x
  have h_int_le : ∫ t in Set.Ioo (-T) T, ‖charFun μ_n t - charFun (gaussianReal 0 1) t‖ / |t| ≤
      2 * (ρ / (σ ^ 3 * √n)) * I₀ := by
    have h_mono : ∫ t in Set.Ioo (-T) T, ‖charFun μ_n t - charFun (gaussianReal 0 1) t‖ / |t| ≤
        ∫ t in Set.Ioo (-T) T, 2 * (ρ / (σ ^ 3 * √n)) * g_int t := by
      refine setIntegral_mono_on hInt ((hg_int_integrable.const_mul _).integrableOn) measurableSet_Ioo
        fun t ht => ?_
      by_cases ht0 : t = 0
      · subst ht0; simp [g_int]
      · have h_le := h_cf_bound t ht
        calc ‖charFun μ_n t - charFun (gaussianReal 0 1) t‖ / |t|
          _ ≤ (2 * (ρ / (σ ^ 3 * √n)) * (|t| ^ 3 / 6 + t ^ 4 / 8) * Real.exp (-t ^ 2 / 4)) / |t| := by
              gcongr
          _ = 2 * (ρ / (σ ^ 3 * √n)) * g_int t := by
              dsimp [g_int]
              have h4 : t ^ 4 = |t| ^ 4 := calc
                t ^ 4 = (t ^ 2) ^ 2 := by ring
                _ = (|t| ^ 2) ^ 2 := by rw [sq_abs]
                _ = |t| ^ 4 := by ring
              have h2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
              rw [h4, h2]
              field_simp [abs_ne_zero.mpr ht0]
    refine h_mono.trans ?_
    rw [integral_const_mul]
    have h_all : ∫ t in Set.Ioo (-T) T, g_int t ≤ I₀ :=
      setIntegral_le_integral hg_int_integrable (ae_of_all _ fun t => by dsimp [g_int]; positivity)
    gcongr
  have h_tail_eq : 24 * (1 / √(2 * Real.pi)) / (Real.pi * T) =
      (96 / (Real.pi * √(2 * Real.pi))) * (ρ / (σ ^ 3 * √n)) := by
    dsimp [T]
    field_simp [hσ.ne', hsn_pos.ne', hρ_pos.ne', Real.pi_ne_zero]
    ring
  calc |cdf μ_n x - cdf (gaussianReal 0 1) x|
    _ ≤ (2 / Real.pi) * (∫ t in Set.Ioo (-T) T, ‖charFun μ_n t - charFun (gaussianReal 0 1) t‖ / |t|) +
          24 * (1 / √(2 * Real.pi)) / (Real.pi * T) := h_es
    _ ≤ (2 / Real.pi) * (2 * (ρ / (σ ^ 3 * √n)) * I₀) +
          (96 / (Real.pi * √(2 * Real.pi))) * (ρ / (σ ^ 3 * √n)) := by
        rw [h_tail_eq]
        gcongr
    _ = C * ρ / (σ ^ 3 * √n) := by
        dsimp [C]; ring

end BerryEsseen
