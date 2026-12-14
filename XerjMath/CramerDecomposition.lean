/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Cramér's Decomposition Theorem

This file formalizes Cramér's decomposition theorem (`Q2226640`):
if `X` and `Y` are independent real-valued random variables on a probability space `(Ω, P)`
whose sum `X + Y` has a Gaussian distribution `gaussianReal μ v`, then both `X` and `Y`
have Gaussian distributions.

## Main results
- `CramerDecomposition.entire_quadratic_of_re_le_quadratic`: Liouville / Borel-Carathéodory
  rigidity for entire functions `g : ℂ → ℂ` with `g 0 = 0` and `(g z).re ≤ A * ‖z‖^2 + B`.
- `CramerDecomposition.exists_entire_log_of_ne_zero`: every nowhere-vanishing entire function
  `φ : ℂ → ℂ` with `φ 0 = 1` admits an entire logarithm `g` with `g 0 = 0` and `exp (g z) = φ z`.
- `CramerDecomposition.cramer_decomposition`: Cramér's decomposition theorem.
-/

namespace CramerDecomposition

open MeasureTheory ProbabilityTheory Complex Filter Topology
open scoped Real NNReal ENNReal

/-! ### Section 1: Entire functions with quadratic real-part growth -/

private lemma circleIntegral_re_eq_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hg0 : g 0 = 0) {R : ℝ} (hR : 0 < R) :
    ∫ θ in (0 : ℝ)..(2 * π), (g (circleMap 0 R θ)).re = 0 := by
  have h_cauchy : ∮ z in C(0, R), (1 / z) • g z = (2 * π * I) • g 0 := by
    simpa using (hg.differentiableOn (s := Metric.closedBall 0 R)).circleIntegral_one_div_sub_center_pow_smul hR 0
  rw [hg0, smul_zero] at h_cauchy
  simp only [circleIntegral, deriv_circleMap, smul_eq_mul, one_div] at h_cauchy
  have h_eq : ∀ θ : ℝ, ((circleMap 0 R θ)⁻¹ * (circleMap 0 R θ * I) * g (circleMap 0 R θ)) =
      I * g (circleMap 0 R θ) := by
    intro θ
    have hne : circleMap 0 R θ ≠ 0 := by simp [circleMap, hR.ne', Complex.exp_ne_zero]
    field_simp [hne]
  have h_int : ∫ θ in (0 : ℝ)..(2 * π), I * g (circleMap 0 R θ) = 0 := by
    convert h_cauchy using 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← h_eq θ]; ring
  rw [intervalIntegral.integral_const_mul, mul_eq_zero] at h_int
  rcases h_int with hI | h_int
  · exact absurd hI I_ne_zero
  · have h_re := congrArg Complex.re h_int
    rw [Complex.zero_re] at h_re
    have h_int_re : (∫ θ in (0 : ℝ)..(2 * π), g (circleMap 0 R θ)).re =
        ∫ θ in (0 : ℝ)..(2 * π), (g (circleMap 0 R θ)).re := by
      have h_cont : Continuous (fun θ : ℝ => g (circleMap 0 R θ)) :=
        hg.continuous.comp (continuous_circleMap 0 R)
      exact (Complex.reCLM.intervalIntegral_comp_comm
        (h_cont.intervalIntegrable 0 (2 * π))).symm
    linarith

private lemma iteratedDeriv_eq_integral_re {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    iteratedDeriv n g 0 / (n.factorial : ℂ) =
      (1 / (π * (R : ℂ) ^ n)) *
        ∫ θ in (0 : ℝ)..(2 * π),
          ((g (circleMap 0 R θ)).re : ℂ) * Complex.exp (-(n : ℂ) * θ * I) := by
  have h_cauchy := (hg.differentiableOn (s := Metric.closedBall 0 R)).circleIntegral_one_div_sub_center_pow_smul hR n
  have h_zero : ∮ z in C(0, R), z ^ (n - 1) • g z = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le Set.countable_empty
      (((continuous_id.pow (n - 1)).smul hg.continuous).continuousOn) fun z _ => ?_
    exact (differentiableAt_id.pow (n - 1)).smul (hg z)
  have h_conj : ∫ θ in (0 : ℝ)..(2 * π),
      starRingEnd ℂ (g (circleMap 0 R θ)) * Complex.exp (-(n : ℂ) * θ * I) = 0 := by
    have h_eq0 : ∫ θ in (0 : ℝ)..(2 * π),
        g (circleMap 0 R θ) * Complex.exp ((n : ℂ) * θ * I) = 0 := by
      simp only [circleIntegral, deriv_circleMap, smul_eq_mul] at h_zero
      have h_integrand : ∀ θ : ℝ,
          circleMap 0 R θ * I * (circleMap 0 R θ ^ (n - 1) * g (circleMap 0 R θ)) =
          ((R : ℂ) ^ n * I) * (g (circleMap 0 R θ) * Complex.exp ((n : ℂ) * θ * I)) := by
        intro θ
        simp only [circleMap, zero_add, mul_pow, ← Complex.exp_natCast_mul]
        have : (R : ℂ) * (R : ℂ) ^ (n - 1) = (R : ℂ) ^ n := by
          conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
          ring
        calc (R : ℂ) * Complex.exp (θ * I) * I *
              ((R : ℂ) ^ (n - 1) * Complex.exp (↑(n - 1) * (θ * I)) * g _)
          _ = ((R : ℂ) * (R : ℂ) ^ (n - 1)) * I * g _ *
                (Complex.exp (θ * I) * Complex.exp (↑(n - 1) * (θ * I))) := by ring
          _ = (R : ℂ) ^ n * I * g _ * Complex.exp (θ * I + ↑(n - 1) * (θ * I)) := by
                rw [this, Complex.exp_add]
          _ = ((R : ℂ) ^ n * I) * (g _ * Complex.exp ((n : ℂ) * θ * I)) := by
                have hn_eq : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
                  rw [Nat.cast_sub hn, Nat.cast_one]
                have hexp : θ * I + ↑(n - 1) * (θ * I) = (n : ℂ) * θ * I := by
                  rw [hn_eq]; ring
                rw [hexp]; ring
      have h_int : ∫ θ in (0 : ℝ)..(2 * π),
          ((R : ℂ) ^ n * I) * (g (circleMap 0 R θ) * Complex.exp ((n : ℂ) * θ * I)) = 0 := by
        convert h_zero using 1
        refine intervalIntegral.integral_congr fun θ _ => ?_
        exact (h_integrand θ).symm
      rw [intervalIntegral.integral_const_mul, mul_eq_zero] at h_int
      rcases h_int with hRI | h_res
      · exfalso
        exact mul_ne_zero (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hR.ne')) I_ne_zero hRI
      · exact h_res
    have h_star := congrArg (starRingEnd ℂ) h_eq0
    rw [map_zero] at h_star
    have h_cont : Continuous (fun θ : ℝ => g (circleMap 0 R θ) * Complex.exp ((n : ℂ) * θ * I)) :=
      (hg.continuous.comp (continuous_circleMap 0 R)).mul (by fun_prop)
    have h_comm : ∫ θ in (0 : ℝ)..(2 * π),
          starRingEnd ℂ (g (circleMap 0 R θ) * Complex.exp ((n : ℂ) * θ * I)) =
        starRingEnd ℂ
          (∫ θ in (0 : ℝ)..(2 * π), g (circleMap 0 R θ) * Complex.exp ((n : ℂ) * θ * I)) := by
      have hi := h_cont.intervalIntegrable (μ := volume) 0 (2 * π)
      have hi_conj := (Complex.conjCLE.continuous.comp h_cont).intervalIntegrable (μ := volume) 0 (2 * π)
      apply Complex.ext
      · calc (∫ θ in (0 : ℝ)..(2 * π),
              starRingEnd ℂ (g (circleMap 0 R θ) * Complex.exp ((n : ℂ) * θ * I))).re
          _ = ∫ θ in (0 : ℝ)..(2 * π),
                (starRingEnd ℂ (g (circleMap 0 R θ) * Complex.exp ((n : ℂ) * θ * I))).re :=
              (Complex.reCLM.intervalIntegral_comp_comm hi_conj).symm
          _ = ∫ θ in (0 : ℝ)..(2 * π),
                (g (circleMap 0 R θ) * Complex.exp ((n : ℂ) * θ * I)).re := by
              simp only [Complex.conj_re]
          _ = (∫ θ in (0 : ℝ)..(2 * π),
                g (circleMap 0 R θ) * Complex.exp ((n : ℂ) * θ * I)).re :=
              Complex.reCLM.intervalIntegral_comp_comm hi
          _ = (starRingEnd ℂ (∫ θ in (0 : ℝ)..(2 * π),
                g (circleMap 0 R θ) * Complex.exp ((n : ℂ) * θ * I))).re := by
              simp only [Complex.conj_re]
      · calc (∫ θ in (0 : ℝ)..(2 * π),
              starRingEnd ℂ (g (circleMap 0 R θ) * Complex.exp ((n : ℂ) * θ * I))).im
          _ = ∫ θ in (0 : ℝ)..(2 * π),
                (starRingEnd ℂ (g (circleMap 0 R θ) * Complex.exp ((n : ℂ) * θ * I))).im :=
              (Complex.imCLM.intervalIntegral_comp_comm hi_conj).symm
          _ = ∫ θ in (0 : ℝ)..(2 * π),
                -(g (circleMap 0 R θ) * Complex.exp ((n : ℂ) * θ * I)).im := by
              simp only [Complex.conj_im]
          _ = -(∫ θ in (0 : ℝ)..(2 * π),
                (g (circleMap 0 R θ) * Complex.exp ((n : ℂ) * θ * I)).im) :=
              intervalIntegral.integral_neg
          _ = -(∫ θ in (0 : ℝ)..(2 * π),
                g (circleMap 0 R θ) * Complex.exp ((n : ℂ) * θ * I)).im :=
              congrArg Neg.neg (Complex.imCLM.intervalIntegral_comp_comm hi)
          _ = (starRingEnd ℂ (∫ θ in (0 : ℝ)..(2 * π),
                g (circleMap 0 R θ) * Complex.exp ((n : ℂ) * θ * I))).im := by
              simp only [Complex.conj_im]
    rw [h_star] at h_comm
    refine Eq.trans ?_ h_comm
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_natCast, Complex.conj_ofReal, Complex.conj_I]
    congr 2; ring
  have h_main : ∫ θ in (0 : ℝ)..(2 * π),
      g (circleMap 0 R θ) * Complex.exp (-(n : ℂ) * θ * I) =
      (2 * π * (R : ℂ) ^ n) * (iteratedDeriv n g 0 / (n.factorial : ℂ)) := by
    simp only [circleIntegral, deriv_circleMap, smul_eq_mul, one_div, sub_zero] at h_cauchy
    have h_integrand : ∀ θ : ℝ,
        circleMap 0 R θ * I * ((circleMap 0 R θ ^ (n + 1))⁻¹ * g (circleMap 0 R θ)) =
        (I / (R : ℂ) ^ n) * (g (circleMap 0 R θ) * Complex.exp (-(n : ℂ) * θ * I)) := by
      intro θ
      have hR_c : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      have hexp : Complex.exp (θ * I) * Complex.exp (-(↑(n + 1) * (θ * I))) =
          Complex.exp (-(n : ℂ) * θ * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc circleMap 0 R θ * I * ((circleMap 0 R θ ^ (n + 1))⁻¹ * g (circleMap 0 R θ))
        _ = (R : ℂ) * Complex.exp (θ * I) * I *
              ((((R : ℂ) ^ n * (R : ℂ)) * Complex.exp (↑(n + 1) * (θ * I)))⁻¹ * g (circleMap 0 R θ)) := by
            simp only [circleMap, zero_add, mul_pow, ← Complex.exp_natCast_mul]
            rw [pow_succ (R : ℂ) n]
        _ = (R : ℂ) * Complex.exp (θ * I) * I *
              ((R : ℂ)⁻¹ * ((R : ℂ) ^ n)⁻¹ * Complex.exp (-(↑(n + 1) * (θ * I))) * g (circleMap 0 R θ)) := by
            rw [mul_inv, mul_inv, ← Complex.exp_neg]; ring
        _ = (I / (R : ℂ) ^ n) * ((R : ℂ) * (R : ℂ)⁻¹) *
              (g (circleMap 0 R θ) * (Complex.exp (θ * I) * Complex.exp (-(↑(n + 1) * (θ * I))))) := by ring
        _ = (I / (R : ℂ) ^ n) * (g (circleMap 0 R θ) * Complex.exp (-(n : ℂ) * θ * I)) := by
            rw [mul_inv_cancel₀ hR_c, mul_one, hexp]
    have h_int : (I / (R : ℂ) ^ n) * ∫ θ in (0 : ℝ)..(2 * π),
        g (circleMap 0 R θ) * Complex.exp (-(n : ℂ) * θ * I) =
        (2 * π * I) * (iteratedDeriv n g 0 / (n.factorial : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      calc ∫ θ in (0 : ℝ)..(2 * π),
            (I / (R : ℂ) ^ n) * (g (circleMap 0 R θ) * Complex.exp (-(n : ℂ) * θ * I))
        _ = ∫ θ in (0 : ℝ)..(2 * π),
              circleMap 0 R θ * I * ((circleMap 0 R θ ^ (n + 1))⁻¹ * g (circleMap 0 R θ)) := by
            refine intervalIntegral.integral_congr fun θ _ => (h_integrand θ).symm
        _ = (2 * π * I / (n.factorial : ℂ)) * iteratedDeriv n g 0 := h_cauchy
        _ = (2 * π * I) * (iteratedDeriv n g 0 / (n.factorial : ℂ)) := by ring
    have hR_c : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hIR : I / (R : ℂ) ^ n ≠ 0 := div_ne_zero I_ne_zero (pow_ne_zero n hR_c)
    calc ∫ θ in (0 : ℝ)..(2 * π), g (circleMap 0 R θ) * Complex.exp (-(n : ℂ) * θ * I)
      _ = ((I / (R : ℂ) ^ n)⁻¹) * ((I / (R : ℂ) ^ n) *
            ∫ θ in (0 : ℝ)..(2 * π), g (circleMap 0 R θ) * Complex.exp (-(n : ℂ) * θ * I)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hIR, one_mul]
      _ = ((I / (R : ℂ) ^ n)⁻¹) * ((2 * π * I) * (iteratedDeriv n g 0 / (n.factorial : ℂ))) := by
          rw [h_int]
      _ = (2 * π * (R : ℂ) ^ n) * (iteratedDeriv n g 0 / (n.factorial : ℂ)) := by
          field_simp [hR_c, I_ne_zero]
  have h_sum : ∫ θ in (0 : ℝ)..(2 * π),
      ((g (circleMap 0 R θ)).re : ℂ) * Complex.exp (-(n : ℂ) * θ * I) =
      (π * (R : ℂ) ^ n) * (iteratedDeriv n g 0 / (n.factorial : ℂ)) := by
    have h1 : IntervalIntegrable (fun θ : ℝ => g (circleMap 0 R θ) * Complex.exp (-(n : ℂ) * θ * I))
        volume 0 (2 * π) :=
      ((hg.continuous.comp (continuous_circleMap 0 R)).mul (by fun_prop)).intervalIntegrable 0 (2 * π)
    have h2 : IntervalIntegrable (fun θ : ℝ => starRingEnd ℂ (g (circleMap 0 R θ)) *
        Complex.exp (-(n : ℂ) * θ * I)) volume 0 (2 * π) :=
      ((Complex.conjCLE.continuous.comp (hg.continuous.comp (continuous_circleMap 0 R))).mul
        (by fun_prop)).intervalIntegrable 0 (2 * π)
    have h_add := intervalIntegral.integral_add h1 h2
    rw [h_main, h_conj, add_zero] at h_add
    have h_2re : ∀ θ : ℝ,
        g (circleMap 0 R θ) * Complex.exp (-(n : ℂ) * θ * I) +
          starRingEnd ℂ (g (circleMap 0 R θ)) * Complex.exp (-(n : ℂ) * θ * I) =
        2 * (((g (circleMap 0 R θ)).re : ℂ) * Complex.exp (-(n : ℂ) * θ * I)) := by
      intro θ
      have hre : g (circleMap 0 R θ) + starRingEnd ℂ (g (circleMap 0 R θ)) =
          2 * ((g (circleMap 0 R θ)).re : ℂ) := by
        apply Complex.ext <;> simp; ring
      calc g (circleMap 0 R θ) * Complex.exp (-(n : ℂ) * θ * I) +
            starRingEnd ℂ (g (circleMap 0 R θ)) * Complex.exp (-(n : ℂ) * θ * I)
        _ = (g (circleMap 0 R θ) + starRingEnd ℂ (g (circleMap 0 R θ))) *
              Complex.exp (-(n : ℂ) * θ * I) := by ring
        _ = 2 * (((g (circleMap 0 R θ)).re : ℂ) * Complex.exp (-(n : ℂ) * θ * I)) := by
            rw [hre]; ring
    have h_eq_2 : (2 : ℂ) * ∫ θ in (0 : ℝ)..(2 * π),
        ((g (circleMap 0 R θ)).re : ℂ) * Complex.exp (-(n : ℂ) * θ * I) =
        (2 * π * (R : ℂ) ^ n) * (iteratedDeriv n g 0 / (n.factorial : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      calc ∫ θ in (0 : ℝ)..(2 * π),
            2 * (((g (circleMap 0 R θ)).re : ℂ) * Complex.exp (-(n : ℂ) * θ * I))
        _ = ∫ θ in (0 : ℝ)..(2 * π),
              (g (circleMap 0 R θ) * Complex.exp (-(n : ℂ) * θ * I) +
                starRingEnd ℂ (g (circleMap 0 R θ)) * Complex.exp (-(n : ℂ) * θ * I)) := by
            refine intervalIntegral.integral_congr fun θ _ => (h_2re θ).symm
        _ = (2 * π * (R : ℂ) ^ n) * (iteratedDeriv n g 0 / (n.factorial : ℂ)) := h_add
    calc ∫ θ in (0 : ℝ)..(2 * π),
          ((g (circleMap 0 R θ)).re : ℂ) * Complex.exp (-(n : ℂ) * θ * I)
      _ = (2 : ℂ)⁻¹ * ((2 : ℂ) * ∫ θ in (0 : ℝ)..(2 * π),
            ((g (circleMap 0 R θ)).re : ℂ) * Complex.exp (-(n : ℂ) * θ * I)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]
      _ = (π * (R : ℂ) ^ n) * (iteratedDeriv n g 0 / (n.factorial : ℂ)) := by
          rw [h_eq_2]; ring
  rw [h_sum]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hR_c : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  field_simp [hpi, hR_c]

/-- **Borel-Carathéodory / Liouville quadratic rigidity**:
if `g : ℂ → ℂ` is entire with `g 0 = 0` and `(g z).re ≤ A * ‖z‖ ^ 2 + B` for all `z : ℂ`,
then `g z = deriv g 0 * z + (iteratedDeriv 2 g 0 / 2) * z ^ 2` for all `z : ℂ`. -/
theorem entire_quadratic_of_re_le_quadratic {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hg0 : g 0 = 0) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h_re : ∀ z : ℂ, (g z).re ≤ A * ‖z‖ ^ 2 + B) :
    ∀ z : ℂ, g z = deriv g 0 * z + (iteratedDeriv 2 g 0 / 2) * z ^ 2 := by
  have h_coeff_zero : ∀ n : ℕ, 3 ≤ n → iteratedDeriv n g 0 = 0 := by
    intro n hn
    have h_norm_le : ∀ R : ℝ, 1 ≤ R →
        ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ≤ 4 * (A * R ^ 2 + B) / R ^ n := by
      intro R hR1
      have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
      rw [iteratedDeriv_eq_integral_re hg (by omega) hR, norm_mul, one_div, norm_inv,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
      have h_int_norm : ‖∫ θ in (0 : ℝ)..(2 * π),
          ((g (circleMap 0 R θ)).re : ℂ) * Complex.exp (-(n : ℂ) * θ * I)‖ ≤
          ∫ θ in (0 : ℝ)..(2 * π), |(g (circleMap 0 R θ)).re| := by
        calc ‖∫ θ in (0 : ℝ)..(2 * π),
              ((g (circleMap 0 R θ)).re : ℂ) * Complex.exp (-(n : ℂ) * θ * I)‖
          _ ≤ ∫ θ in (0 : ℝ)..(2 * π),
                ‖((g (circleMap 0 R θ)).re : ℂ) * Complex.exp (-(n : ℂ) * θ * I)‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by positivity)
          _ = ∫ θ in (0 : ℝ)..(2 * π), |(g (circleMap 0 R θ)).re| := by
              refine intervalIntegral.integral_congr fun θ _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have h_exp1 : ‖Complex.exp (-(n : ℂ) * θ * I)‖ = 1 := by
                rw [show -(n : ℂ) * θ * I = ((-(n : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
                exact Complex.norm_exp_ofReal_mul_I _
              rw [h_exp1, mul_one]
      have h_abs_int : ∫ θ in (0 : ℝ)..(2 * π), |(g (circleMap 0 R θ)).re| ≤
          4 * π * (A * R ^ 2 + B) := by
        have h_cont : Continuous (fun θ : ℝ => (g (circleMap 0 R θ)).re) :=
          Complex.continuous_re.comp (hg.continuous.comp (continuous_circleMap 0 R))
        have h_le_pt : ∀ θ : ℝ, |(g (circleMap 0 R θ)).re| ≤
            2 * (A * R ^ 2 + B) - (g (circleMap 0 R θ)).re := by
          intro θ
          have h_re_le : (g (circleMap 0 R θ)).re ≤ A * R ^ 2 + B := by
            have := h_re (circleMap 0 R θ)
            rwa [norm_circleMap_zero, abs_of_pos hR] at this
          have hM : 0 ≤ A * R ^ 2 + B := by positivity
          rcases le_total 0 (g (circleMap 0 R θ)).re with h0 | h0
          · rw [abs_of_nonneg h0]; linarith
          · rw [abs_of_nonpos h0]; linarith
        calc ∫ θ in (0 : ℝ)..(2 * π), |(g (circleMap 0 R θ)).re|
          _ ≤ ∫ θ in (0 : ℝ)..(2 * π), (2 * (A * R ^ 2 + B) - (g (circleMap 0 R θ)).re) := by
              refine intervalIntegral.integral_mono_on (by positivity)
                (h_cont.abs.intervalIntegrable 0 (2 * π))
                ((continuous_const.sub h_cont).intervalIntegrable 0 (2 * π)) fun θ _ => h_le_pt θ
          _ = (∫ _θ in (0 : ℝ)..(2 * π), 2 * (A * R ^ 2 + B)) -
                ∫ θ in (0 : ℝ)..(2 * π), (g (circleMap 0 R θ)).re :=
              intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 (2 * π))
                (h_cont.intervalIntegrable 0 (2 * π))
          _ = 4 * π * (A * R ^ 2 + B) := by
              rw [circleIntegral_re_eq_zero hg hg0 hR, sub_zero, intervalIntegral.integral_const,
                sub_zero, smul_eq_mul]
              ring
      calc (π * R ^ n)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * π),
            ((g (circleMap 0 R θ)).re : ℂ) * Complex.exp (-(n : ℂ) * θ * I)‖
        _ ≤ (π * R ^ n)⁻¹ * (4 * π * (A * R ^ 2 + B)) := by
            gcongr; exact h_int_norm.trans h_abs_int
        _ = 4 * (A * R ^ 2 + B) / R ^ n := by
            field_simp [Real.pi_ne_zero, hR.ne']
    have h_tendsto : Tendsto (fun R : ℝ => 4 * (A * R ^ 2 + B) / R ^ n) atTop (𝓝 0) := by
      have h_eq : ∀ R : ℝ, 1 ≤ R →
          4 * (A * R ^ 2 + B) / R ^ n = (4 * A) / R ^ (n - 2) + (4 * B) / R ^ n := by
        intro R hR1
        have hR : R ≠ 0 := by linarith
        have hRn : R ^ n = R ^ 2 * R ^ (n - 2) := by
          conv_lhs => rw [show n = 2 + (n - 2) by omega, pow_add]
        field_simp [hR]
        rw [hRn]; ring
      refine Tendsto.congr' ((eventually_ge_atTop 1).mono fun R hR1 => (h_eq R hR1).symm) ?_
      have h1 : Tendsto (fun R : ℝ => (4 * A) / R ^ (n - 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
      have h2 : Tendsto (fun R : ℝ => (4 * B) / R ^ n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
      simpa using h1.add h2
    have h_zero_norm : ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds h_tendsto
        ((eventually_ge_atTop 1).mono fun R hR1 => h_norm_le R hR1)
    have h_div_zero : iteratedDeriv n g 0 / (n.factorial : ℂ) = 0 :=
      norm_le_zero_iff.mp h_zero_norm
    rwa [div_eq_zero_iff, Nat.cast_eq_zero, or_iff_left (Nat.factorial_ne_zero n)] at h_div_zero
  -- Now use the global power series of `g` at `0`
  intro z
  have h_fps := hg.hasFPowerSeriesOnBall 0 one_pos
  have h_sum : HasSum (fun k : ℕ => cauchyPowerSeries g 0 (1 : ℝ≥0) k fun _ => z) (g z) := by
    have h0 := h_fps.hasSum (y := z) (by simp)
    simpa only [zero_add] using h0
  have h_coeff : ∀ k : ℕ, (cauchyPowerSeries g 0 (1 : ℝ≥0) k fun _ => z) =
      (iteratedDeriv k g 0 / (k.factorial : ℂ)) * z ^ k := by
    intro k
    simp only [cauchyPowerSeries_apply, NNReal.coe_one]
    have h_cauchy := (hg.differentiableOn (s := Metric.closedBall 0 1)).circleIntegral_one_div_sub_center_pow_smul one_pos k
    simp only [one_div] at h_cauchy
    have h_pull : (∮ z_1 in C(0, 1), (z / (z_1 - 0)) ^ k • (z_1 - 0)⁻¹ • g z_1) =
        z ^ k • ∮ z_1 in C(0, 1), ((z_1 - 0) ^ (k + 1))⁻¹ • g z_1 := by
      rw [← circleIntegral.integral_smul]
      congr 1; ext z_1
      simp only [smul_eq_mul, div_pow, pow_succ]
      ring
    rw [h_pull, h_cauchy, smul_smul, smul_smul, smul_eq_mul]
    have h2pi : (2 * π * I) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    field_simp [h2pi]
  have h_sum' : HasSum (fun k : ℕ => (iteratedDeriv k g 0 / (k.factorial : ℂ)) * z ^ k) (g z) := by
    simpa only [h_coeff] using h_sum
  have h_fin : HasSum (fun k : ℕ => (iteratedDeriv k g 0 / (k.factorial : ℂ)) * z ^ k)
      (∑ k ∈ Finset.range 3, (iteratedDeriv k g 0 / (k.factorial : ℂ)) * z ^ k) := by
    refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [h_coeff_zero k hk, zero_div, zero_mul]
  have h_eq := h_sum'.unique h_fin
  rw [h_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [iteratedDeriv_zero, hg0, Nat.factorial_zero, Nat.cast_one, pow_zero,
    mul_one, zero_add, iteratedDeriv_one, Nat.factorial_one, div_one, pow_one, Nat.factorial_two,
    Nat.cast_ofNat]

/-! ### Section 2: Entire logarithm of a nowhere-vanishing entire function -/

/-- Every nowhere-vanishing entire function `φ : ℂ → ℂ` with `φ 0 = 1` has an entire logarithm
`g : ℂ → ℂ` with `g 0 = 0` and `Complex.exp (g z) = φ z` for all `z : ℂ`. -/
theorem exists_entire_log_of_ne_zero {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ)
    (hφ0 : φ 0 = 1) (hφ_ne : ∀ z : ℂ, φ z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 0 ∧ ∀ z : ℂ, Complex.exp (g z) = φ z := by
  let ψ : ℂ → ℂ := fun z => deriv φ z / φ z
  have hψ : Differentiable ℂ ψ := hφ.deriv.div hφ hφ_ne
  let g : ℂ → ℂ := fun z => ∫ t in (0 : ℝ)..1, z * ψ ((t : ℂ) * z)
  have hg_zero : g 0 = 0 := by simp [g]
  -- Show `HasDerivAt g (ψ z) z` by differentiating under the integral sign and FTC
  have hg_deriv : ∀ z : ℂ, HasDerivAt g (ψ z) z := by
    intro z₀
    let R : ℝ := ‖z₀‖ + 1
    have hR : 0 < R := by positivity
    let M : ℝ := sSup ((fun w => ‖ψ w‖) '' Metric.closedBall 0 R) +
      R * sSup ((fun w => ‖deriv ψ w‖) '' Metric.closedBall 0 R)
    have h_ball_comp : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
    obtain ⟨C₁, hC₁⟩ := (h_ball_comp.image hψ.continuous.norm).bddAbove
    obtain ⟨C₂, hC₂⟩ := (h_ball_comp.image hψ.deriv.continuous.norm).bddAbove
    have hC₁' : ∀ w ∈ Metric.closedBall (0 : ℂ) R, ‖ψ w‖ ≤ C₁ := fun w hw =>
      hC₁ (Set.mem_image_of_mem _ hw)
    have hC₂' : ∀ w ∈ Metric.closedBall (0 : ℂ) R, ‖deriv ψ w‖ ≤ C₂ := fun w hw =>
      hC₂ (Set.mem_image_of_mem _ hw)
    have hψ_cont_t : ∀ z : ℂ, Continuous (fun t : ℝ => z * ψ ((t : ℂ) * z)) := fun z =>
      continuous_const.mul (hψ.continuous.comp (Complex.continuous_ofReal.mul continuous_const))
    have hψ'_cont_t : Continuous (fun t : ℝ =>
        ψ ((t : ℂ) * z₀) + z₀ * ((t : ℂ) * deriv ψ ((t : ℂ) * z₀))) :=
      (hψ.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).add
        (continuous_const.mul (Complex.continuous_ofReal.mul
          (hψ.deriv.continuous.comp (Complex.continuous_ofReal.mul continuous_const))))
    have h_diff_int : HasDerivAt g
        (∫ t in (0 : ℝ)..1, (ψ ((t : ℂ) * z₀) + z₀ * ((t : ℂ) * deriv ψ ((t : ℂ) * z₀)))) z₀ := by
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun z (t : ℝ) => z * ψ ((t : ℂ) * z))
        (F' := fun z (t : ℝ) => ψ ((t : ℂ) * z) + z * ((t : ℂ) * deriv ψ ((t : ℂ) * z)))
        (bound := fun _ => max C₁ 0 + R * max C₂ 0)
        (Metric.ball_mem_nhds z₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
      · filter_upwards with z
        exact (hψ_cont_t z).aestronglyMeasurable
      · exact (hψ_cont_t z₀).intervalIntegrable 0 1
      · exact hψ'_cont_t.aestronglyMeasurable
      · filter_upwards with t ht z hz
        have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := by
          simpa [Set.uIoc_of_le (zero_le_one' ℝ)] using Set.Ioc_subset_Icc_self ht
        have hz_R : ‖z‖ ≤ R := by
          have := Metric.mem_ball.mp hz
          rw [dist_eq_norm] at this
          linarith [norm_sub_norm_le z z₀]
        have htz_R : (t : ℂ) * z ∈ Metric.closedBall (0 : ℂ) R := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg ht01.1]
          exact (mul_le_of_le_one_left (norm_nonneg z) ht01.2).trans hz_R
        have h1 : ‖ψ ((t : ℂ) * z)‖ ≤ max C₁ 0 := (hC₁' _ htz_R).trans (le_max_left _ _)
        have h2 : ‖deriv ψ ((t : ℂ) * z)‖ ≤ max C₂ 0 := (hC₂' _ htz_R).trans (le_max_left _ _)
        calc ‖ψ ((t : ℂ) * z) + z * ((t : ℂ) * deriv ψ ((t : ℂ) * z))‖
          _ ≤ ‖ψ ((t : ℂ) * z)‖ + ‖z‖ * (|t| * ‖deriv ψ ((t : ℂ) * z)‖) := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ max C₁ 0 + R * (1 * max C₂ 0) := by
              rw [abs_of_nonneg ht01.1]
              refine add_le_add h1 (mul_le_mul hz_R ?_ (mul_nonneg ht01.1 (norm_nonneg _)) hR.le)
              gcongr
              exact ht01.2
          _ = max C₁ 0 + R * max C₂ 0 := by ring
      · exact (continuous_const : Continuous fun _ : ℝ => max C₁ 0 + R * max C₂ 0).intervalIntegrable 0 1
      · filter_upwards with t _ z _
        have h_mul : HasDerivAt (fun w : ℂ => (t : ℂ) * w) (t : ℂ) z := by
          simpa using (hasDerivAt_id z).const_mul (t : ℂ)
        have h_comp : HasDerivAt (fun w : ℂ => ψ ((t : ℂ) * w)) (deriv ψ ((t : ℂ) * z) * (t : ℂ)) z :=
          (hψ ((t : ℂ) * z)).hasDerivAt.comp z h_mul
        exact ((hasDerivAt_id z).mul h_comp).congr_deriv (by
          change (1 : ℂ) * ψ ((t : ℂ) * z) + z * (deriv ψ ((t : ℂ) * z) * (t : ℂ)) = _
          ring)
    have h_ftc : ∫ t in (0 : ℝ)..1,
        (ψ ((t : ℂ) * z₀) + z₀ * ((t : ℂ) * deriv ψ ((t : ℂ) * z₀))) = ψ z₀ := by
      have h_deriv_t : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => s * ψ ((s : ℂ) * z₀))
            (ψ ((t : ℂ) * z₀) + z₀ * ((t : ℂ) * deriv ψ ((t : ℂ) * z₀))) t := by
        intro t _
        have h_ofReal : HasDerivAt (fun s : ℝ => (s : ℂ) * z₀) z₀ t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z₀
        have h_comp : HasDerivAt (ψ ∘ fun s : ℝ => (s : ℂ) * z₀) (z₀ • deriv ψ ((t : ℂ) * z₀)) t :=
          (hψ ((t : ℂ) * z₀)).hasDerivAt.scomp t h_ofReal
        change HasDerivAt (fun s : ℝ => ψ ((s : ℂ) * z₀)) (z₀ • deriv ψ ((t : ℂ) * z₀)) t at h_comp
        rw [smul_eq_mul, mul_comm] at h_comp
        have h_id : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        exact (h_id.mul h_comp).congr_deriv (by ring)
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv_t (hψ'_cont_t.intervalIntegrable 0 1)
    rwa [h_ftc] at h_diff_int
  have hg_diff : Differentiable ℂ g := fun z => (hg_deriv z).differentiableAt
  refine ⟨g, hg_diff, hg_zero, fun z => ?_⟩
  have h_quot : ∀ w : ℂ, HasDerivAt (fun u => φ u * Complex.exp (-g u)) 0 w := by
    intro w
    have h1 := (hφ w).hasDerivAt
    have h2 := (hg_deriv w).neg.cexp
    refine (h1.mul h2).congr_deriv ?_
    have hφw := hφ_ne w
    dsimp [ψ]
    field_simp [hφw]
    ring
  have h_const : φ z * Complex.exp (-g z) = φ 0 * Complex.exp (-g 0) :=
    is_const_of_deriv_eq_zero (fun w => (h_quot w).differentiableAt)
      (fun w => (h_quot w).deriv) z 0
  rw [hφ0, hg_zero, neg_zero, Complex.exp_zero, mul_one, Complex.exp_neg] at h_const
  exact ((mul_inv_eq_one₀ (Complex.exp_ne_zero _)).mp h_const).symm

/-! ### Section 3: Analytic continuation of characteristic functions & Cramér's theorem -/

private lemma integrable_exp_mul_of_indep_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hindep : IndepFun X Y P)
    {μ : ℝ} {v : ℝ≥0} (hsum : P.map (fun ω => X ω + Y ω) = gaussianReal μ v)
    (t : ℝ) :
    Integrable (fun ω => Real.exp (t * X ω)) P ∧
    Integrable (fun ω => Real.exp (t * Y ω)) P := by
  have h_prod_int : Integrable (fun ω => Real.exp (t * (X ω + Y ω))) P := by
    have h_gauss : Integrable (fun z : ℝ => Real.exp (t * z)) (gaussianReal μ v) := by
      simpa [mgf] using integrable_exp_mul_gaussianReal (μ := μ) (v := v) t
    rw [← hsum] at h_gauss
    exact (integrable_map_measure h_gauss.1 (hX_meas.add hY_meas).aemeasurable).mp h_gauss
  have h_indep_exp : IndepFun (fun ω => Real.exp (t * X ω)) (fun ω => Real.exp (t * Y ω)) P :=
    hindep.comp (Real.continuous_exp.comp (continuous_const_mul t)).measurable
      (Real.continuous_exp.comp (continuous_const_mul t)).measurable
  have h_indep_ennreal : IndepFun (fun ω => ENNReal.ofReal (Real.exp (t * X ω)))
      (fun ω => ENNReal.ofReal (Real.exp (t * Y ω))) P :=
    h_indep_exp.comp ENNReal.measurable_ofReal ENNReal.measurable_ofReal
  have h_lint_eq : (∫⁻ ω, ENNReal.ofReal (Real.exp (t * (X ω + Y ω))) ∂P) =
      (∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂P) *
      (∫⁻ ω, ENNReal.ofReal (Real.exp (t * Y ω)) ∂P) := by
    have h_eq : (fun ω => ENNReal.ofReal (Real.exp (t * (X ω + Y ω)))) =
        (fun ω => ENNReal.ofReal (Real.exp (t * X ω)) * ENNReal.ofReal (Real.exp (t * Y ω))) := by
      ext ω
      rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [h_eq]
    exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      ((Real.continuous_exp.comp (continuous_const_mul t)).measurable.comp hX_meas).ennreal_ofReal
      ((Real.continuous_exp.comp (continuous_const_mul t)).measurable.comp hY_meas).ennreal_ofReal
      h_indep_ennreal
  have h_prod_lt : (∫⁻ ω, ENNReal.ofReal (Real.exp (t * (X ω + Y ω))) ∂P) < ⊤ := by
    have h_fin := h_prod_int.2
    rw [HasFiniteIntegral] at h_fin
    simpa [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)] using h_fin
  rw [h_lint_eq] at h_prod_lt
  have hX_pos : 0 < ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂P := by
    refine (MeasureTheory.lintegral_pos_iff_support
      ((Real.continuous_exp.comp (continuous_const_mul t)).measurable.comp hX_meas).ennreal_ofReal).mpr ?_
    have : Function.support (fun ω => ENNReal.ofReal (Real.exp (t * X ω))) = Set.univ := by
      ext ω; simp [Real.exp_pos]
    dsimp only [Function.comp_def]
    rw [this, measure_univ]; exact one_pos
  have hY_pos : 0 < ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Y ω)) ∂P := by
    refine (MeasureTheory.lintegral_pos_iff_support
      ((Real.continuous_exp.comp (continuous_const_mul t)).measurable.comp hY_meas).ennreal_ofReal).mpr ?_
    have : Function.support (fun ω => ENNReal.ofReal (Real.exp (t * Y ω))) = Set.univ := by
      ext ω; simp [Real.exp_pos]
    dsimp only [Function.comp_def]
    rw [this, measure_univ]; exact one_pos
  have hX_lt : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂P < ⊤ := by
    by_contra h_top
    rw [not_lt, top_le_iff] at h_top
    rw [h_top, ENNReal.top_mul hY_pos.ne'] at h_prod_lt
    exact lt_irrefl ⊤ h_prod_lt
  have hY_lt : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Y ω)) ∂P < ⊤ := by
    by_contra h_top
    rw [not_lt, top_le_iff] at h_top
    rw [h_top, ENNReal.mul_top hX_pos.ne'] at h_prod_lt
    exact lt_irrefl ⊤ h_prod_lt
  refine ⟨⟨((Real.continuous_exp.comp (continuous_const_mul t)).measurable.comp hX_meas).aestronglyMeasurable, ?_⟩,
    ⟨((Real.continuous_exp.comp (continuous_const_mul t)).measurable.comp hY_meas).aestronglyMeasurable, ?_⟩⟩
  · rw [HasFiniteIntegral]
    simpa [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)] using hX_lt
  · rw [HasFiniteIntegral]
    simpa [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)] using hY_lt

private lemma differentiable_complex_charFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_meas : Measurable X)
    (h_exp : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) P) :
    Differentiable ℂ (fun z : ℂ => ∫ ω, Complex.exp (I * z * (X ω : ℂ)) ∂P) := by
  intro z₀
  let b_plus := -(z₀.im) + 1
  let b_minus := -(z₀.im) - 1
  have h_bound_int : Integrable (fun ω => Real.exp ((b_plus + 1) * X ω) + Real.exp ((b_plus - 1) * X ω) +
      Real.exp ((b_minus + 1) * X ω) + Real.exp ((b_minus - 1) * X ω)) P :=
    (((h_exp (b_plus + 1)).add (h_exp (b_plus - 1))).add (h_exp (b_minus + 1))).add (h_exp (b_minus - 1))
  have h_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z ω => Complex.exp (I * z * (X ω : ℂ)))
    (F' := fun z ω => (I * (X ω : ℂ)) * Complex.exp (I * z * (X ω : ℂ)))
    (bound := fun ω => Real.exp ((b_plus + 1) * X ω) + Real.exp ((b_plus - 1) * X ω) +
      Real.exp ((b_minus + 1) * X ω) + Real.exp ((b_minus - 1) * X ω))
    (Metric.ball_mem_nhds z₀ one_pos) ?_ ?_ ?_ ?_ h_bound_int ?_
  · exact h_deriv.2.differentiableAt
  · filter_upwards with z
    exact ((Complex.continuous_exp.comp (continuous_const.mul (by fun_prop))).measurable.comp hX_meas).aestronglyMeasurable
  · refine Integrable.mono' (h_exp (-z₀.im)) ?_ (ae_of_all _ fun ω => ?_)
    · exact ((Complex.continuous_exp.comp (continuous_const.mul (by fun_prop))).measurable.comp hX_meas).aestronglyMeasurable
    · rw [Complex.norm_exp, show (I * z₀ * (X ω : ℂ)).re = -z₀.im * X ω by simp [Complex.mul_re]]
  · exact (((Complex.continuous_ofReal.comp_aestronglyMeasurable hX_meas.aestronglyMeasurable).const_mul I).mul
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).comp_aestronglyMeasurable
        hX_meas.aestronglyMeasurable))
  · refine ae_of_all _ fun ω z hz => ?_
    have hz_im : |z.im - z₀.im| ≤ 1 := by
      have h1 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      exact (Complex.abs_im_le_norm (z - z₀)).trans h1.le
    have him_range : b_minus ≤ -z.im ∧ -z.im ≤ b_plus := by
      rcases abs_le.mp hz_im with ⟨h1, h2⟩
      exact ⟨by dsimp [b_minus]; linarith, by dsimp [b_plus]; linarith⟩
    have h_exp_le : Real.exp (-z.im * X ω) ≤ Real.exp (b_plus * X ω) + Real.exp (b_minus * X ω) := by
      rcases le_total 0 (X ω) with hx | hx
      · have : -z.im * X ω ≤ b_plus * X ω := mul_le_mul_of_nonneg_right him_range.2 hx
        linarith [Real.exp_le_exp.mpr this, Real.exp_pos (b_minus * X ω)]
      · have : -z.im * X ω ≤ b_minus * X ω := mul_le_mul_of_nonpos_right him_range.1 hx
        linarith [Real.exp_le_exp.mpr this, Real.exp_pos (b_plus * X ω)]
    have h_abs_x : |X ω| ≤ Real.exp (X ω) + Real.exp (-X ω) := by
      rcases le_total 0 (X ω) with hx | hx
      · rw [abs_of_nonneg hx]
        linarith [Real.add_one_le_exp (X ω), Real.exp_pos (-X ω)]
      · rw [abs_of_nonpos hx]
        linarith [Real.add_one_le_exp (-X ω), Real.exp_pos (X ω)]
    have h_norm_eq : ‖I * (X ω : ℂ) * Complex.exp (I * z * (X ω : ℂ))‖ =
        |X ω| * Real.exp (-z.im * X ω) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp, show (I * z * (X ω : ℂ)).re = -z.im * X ω by simp [Complex.mul_re]]
    rw [h_norm_eq]
    calc |X ω| * Real.exp (-z.im * X ω)
      _ ≤ (Real.exp (X ω) + Real.exp (-X ω)) * (Real.exp (b_plus * X ω) + Real.exp (b_minus * X ω)) :=
          mul_le_mul h_abs_x h_exp_le (Real.exp_pos _).le (by positivity)
      _ = Real.exp ((b_plus + 1) * X ω) + Real.exp ((b_plus - 1) * X ω) +
          Real.exp ((b_minus + 1) * X ω) + Real.exp ((b_minus - 1) * X ω) := by
          simp only [add_mul, mul_add, ← Real.exp_add, sub_mul, one_mul]
          ring_nf
  · refine ae_of_all _ fun ω z _ => ?_
    have h_lin : HasDerivAt (fun w : ℂ => I * w * (X ω : ℂ)) (I * (X ω : ℂ)) z := by
      have := ((hasDerivAt_id z).const_mul I).mul_const (X ω : ℂ)
      simpa using this
    exact h_lin.cexp.congr_deriv (by ring)

/-- **Cramér's decomposition theorem**:
If `X` and `Y` are independent real-valued random variables on a probability space `(Ω, P)`
such that `X + Y` has a Gaussian distribution `gaussianReal μ v`, then both `X` and `Y`
have Gaussian distributions. -/
theorem cramer_decomposition {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hindep : IndepFun X Y P)
    {μ : ℝ} {v : ℝ≥0} (hsum : P.map (fun ω => X ω + Y ω) = gaussianReal μ v) :
    (∃ μ_X : ℝ, ∃ v_X : ℝ≥0, P.map X = gaussianReal μ_X v_X) ∧
    (∃ μ_Y : ℝ, ∃ v_Y : ℝ≥0, P.map Y = gaussianReal μ_Y v_Y) := by
  have h_single : ∀ {U V : Ω → ℝ}, Measurable U → Measurable V → IndepFun U V P →
      (∀ t : ℝ, Integrable (fun ω => Real.exp (t * U ω)) P) →
      (∀ t : ℝ, Integrable (fun ω => Real.exp (t * V ω)) P) →
      P.map (fun ω => U ω + V ω) = gaussianReal μ v →
      ∃ μ_U : ℝ, ∃ v_U : ℝ≥0, P.map U = gaussianReal μ_U v_U := by
    intro U V hU_meas hV_meas hUV_indep hU_exp hV_exp hUV_sum
    let φ_U : ℂ → ℂ := fun z => ∫ ω, Complex.exp (I * z * (U ω : ℂ)) ∂P
    let φ_V : ℂ → ℂ := fun z => ∫ ω, Complex.exp (I * z * (V ω : ℂ)) ∂P
    have hφU_diff : Differentiable ℂ φ_U := differentiable_complex_charFun hU_meas hU_exp
    have hφV_diff : Differentiable ℂ φ_V := differentiable_complex_charFun hV_meas hV_exp
    have h_char_real : ∀ t : ℝ,
        φ_U (t : ℂ) * φ_V (t : ℂ) = Complex.exp (I * (t : ℂ) * (μ : ℂ) - (v : ℂ) * (t : ℂ) ^ 2 / 2) := by
      intro t
      have hU_cf : φ_U (t : ℂ) = charFun (P.map U) t := by
        dsimp [φ_U]
        rw [charFun_apply_real, integral_map hU_meas.aemeasurable (by fun_prop)]
        congr 1; ext ω; congr 1; ring
      have hV_cf : φ_V (t : ℂ) = charFun (P.map V) t := by
        dsimp [φ_V]
        rw [charFun_apply_real, integral_map hV_meas.aemeasurable (by fun_prop)]
        congr 1; ext ω; congr 1; ring
      have h_mul := congr_fun (hUV_indep.charFun_map_fun_add_eq_mul hU_meas.aemeasurable hV_meas.aemeasurable) t
      dsimp only [Pi.mul_apply] at h_mul
      rw [hU_cf, hV_cf, ← h_mul, hUV_sum, charFun_gaussianReal]
      congr 1; ring
    have h_eq_all : ∀ z : ℂ,
        φ_U z * φ_V z = Complex.exp (I * z * (μ : ℂ) - (v : ℂ) * z ^ 2 / 2) := by
      let F : ℂ → ℂ := fun z => φ_U z * φ_V z -
        Complex.exp (I * z * (μ : ℂ) - (v : ℂ) * z ^ 2 / 2)
      have hF_an : AnalyticOnNhd ℂ F Set.univ :=
        ((hφU_diff.mul hφV_diff).sub (by fun_prop : Differentiable ℂ fun z =>
          Complex.exp (I * z * (μ : ℂ) - (v : ℂ) * z ^ 2 / 2))).differentiableOn.analyticOnNhd isOpen_univ
      have h_freq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F z = 0 := by
        rw [Filter.frequently_iff]
        intro s hs
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hs
        rcases hs with ⟨U_nhds, hU_mem, hU_sub⟩
        rcases Metric.mem_nhds_iff.mp hU_mem with ⟨r, hr, hr_sub⟩
        refine ⟨((r / 2 : ℝ) : ℂ), hU_sub ⟨hr_sub ?_, ?_⟩, ?_⟩
        · simp [Metric.mem_ball, dist_zero_right, abs_of_pos hr]; linarith
        · simp [hr.ne']
        · dsimp [F]; rw [h_char_real (r / 2), sub_self]
      have hF_zero : Set.EqOn F 0 Set.univ :=
        hF_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 0) h_freq
      intro z
      exact sub_eq_zero.mp (hF_zero (Set.mem_univ z))
    have hφU_ne : ∀ z : ℂ, φ_U z ≠ 0 := fun z h0 =>
      Complex.exp_ne_zero _ (by rw [← h_eq_all z, h0, zero_mul])
    have hφU_0 : φ_U 0 = 1 := by simp [φ_U]
    obtain ⟨g, hg_diff, hg0, hg_exp⟩ := exists_entire_log_of_ne_zero hφU_diff hφU_0 hφU_ne
    -- Lower bound on `φ_V (-(s : ℂ) * I) = ∫ ω, exp(s * V ω) ∂P`
    have hV_prob_bd : ∃ M : ℝ, 0 ≤ M ∧ (1 / 2 : ℝ) ≤ (P { ω | |V ω| ≤ M }).toReal := by
      have h_tend : Tendsto (fun M : ℕ => P { ω | |V ω| ≤ (M : ℝ) }) atTop (𝓝 (P Set.univ)) := by
        have h_mono : Monotone (fun M : ℕ => { ω | |V ω| ≤ (M : ℝ) }) := fun m n hmn ω h =>
          le_trans (show |V ω| ≤ (m : ℝ) from h) (Nat.cast_le.mpr hmn)
        have h_union : (⋃ M : ℕ, { ω | |V ω| ≤ (M : ℝ) }) = Set.univ := by
          ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact exists_nat_ge |V ω|
        rw [← h_union]
        exact tendsto_measure_iUnion_atTop h_mono
      rw [measure_univ] at h_tend
      have h_ev := h_tend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1))
      rcases h_ev.exists with ⟨M, hM⟩
      refine ⟨M, Nat.cast_nonneg M, ?_⟩
      have hM_lt : P { ω | |V ω| ≤ (M : ℝ) } ≠ ⊤ := measure_ne_top _ _
      exact (by simp : (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞).toReal) ▸ ENNReal.toReal_mono hM_lt hM.le
    rcases hV_prob_bd with ⟨M, hM0, hM_prob⟩
    have hφV_lower : ∀ s : ℝ, (1 / 2 : ℝ) * Real.exp (-|s| * M) ≤
        ∫ ω, Real.exp (s * V ω) ∂P := by
      intro s
      have h_set_meas : MeasurableSet { ω | |V ω| ≤ M } :=
        measurableSet_le hV_meas.abs measurable_const
      calc (1 / 2 : ℝ) * Real.exp (-|s| * M)
        _ ≤ (P { ω | |V ω| ≤ M }).toReal * Real.exp (-|s| * M) := by gcongr
        _ = ∫ _ω in { ω | |V ω| ≤ M }, Real.exp (-|s| * M) ∂P := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def]
        _ ≤ ∫ ω in { ω | |V ω| ≤ M }, Real.exp (s * V ω) ∂P := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
              (hV_exp s).integrableOn h_set_meas fun ω hω => ?_
            refine Real.exp_le_exp.mpr ?_
            have : -(|s| * M) ≤ s * V ω := by
              have h1 : |s * V ω| ≤ |s| * M := by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg s)
              linarith [neg_abs_le (s * V ω)]
            linarith
        _ ≤ ∫ ω, Real.exp (s * V ω) ∂P :=
            setIntegral_le_integral (hV_exp s) (ae_of_all _ fun _ => (Real.exp_pos _).le)
    -- Bound `(g z).re ≤ A * ‖z‖ ^ 2 + B`
    have h_g_re_le : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z : ℂ, (g z).re ≤ A * ‖z‖ ^ 2 + B := by
      refine ⟨(v : ℝ) / 2 + (|μ| + M), |μ| + M + Real.log 2, by positivity, by positivity, fun z => ?_⟩
      have h_norm_exp : Real.exp (g z).re = ‖φ_U z‖ := by
        rw [← Complex.norm_exp, hg_exp z]
      have h_norm_le : ‖φ_U z‖ ≤ ∫ ω, Real.exp (-z.im * U ω) ∂P := by
        calc ‖∫ ω, Complex.exp (I * z * (U ω : ℂ)) ∂P‖
          _ ≤ ∫ ω, ‖Complex.exp (I * z * (U ω : ℂ))‖ ∂P := norm_integral_le_integral_norm _
          _ = ∫ ω, Real.exp (-z.im * U ω) ∂P := by
              refine integral_congr_ae (ae_of_all _ fun ω => ?_)
              dsimp only
              rw [Complex.norm_exp, show (I * z * (U ω : ℂ)).re = -z.im * U ω by simp [Complex.mul_re]]
      have h_int_U_eq : (∫ ω, (Real.exp (-z.im * U ω) : ℂ) ∂P) = φ_U ((z.im : ℂ) * I) := by
        dsimp [φ_U]
        congr 1; ext ω
        rw [Complex.ofReal_exp]
        congr 1
        calc ((-z.im * U ω : ℝ) : ℂ) = (-1 : ℂ) * (z.im : ℂ) * (U ω : ℂ) := by push_cast; ring
          _ = (I * I) * (z.im : ℂ) * (U ω : ℂ) := by rw [Complex.I_mul_I]
          _ = I * ((z.im : ℂ) * I) * (U ω : ℂ) := by ring
      have h_int_V_eq : (∫ ω, (Real.exp (-z.im * V ω) : ℂ) ∂P) = φ_V ((z.im : ℂ) * I) := by
        dsimp [φ_V]
        congr 1; ext ω
        rw [Complex.ofReal_exp]
        congr 1
        calc ((-z.im * V ω : ℝ) : ℂ) = (-1 : ℂ) * (z.im : ℂ) * (V ω : ℂ) := by push_cast; ring
          _ = (I * I) * (z.im : ℂ) * (V ω : ℂ) := by rw [Complex.I_mul_I]
          _ = I * ((z.im : ℂ) * I) * (V ω : ℂ) := by ring
      have h_prod_real : (∫ ω, Real.exp (-z.im * U ω) ∂P) * (∫ ω, Real.exp (-z.im * V ω) ∂P) =
          Real.exp (-z.im * μ + (v : ℝ) * z.im ^ 2 / 2) := by
        have h_c := h_eq_all ((z.im : ℂ) * I)
        rw [← h_int_U_eq, ← h_int_V_eq] at h_c
        have h_re := congrArg Complex.re h_c
        have h_exp_c : I * ((z.im : ℂ) * I) * (μ : ℂ) - (v : ℂ) * ((z.im : ℂ) * I) ^ 2 / 2 =
            ((-z.im * μ + (v : ℝ) * z.im ^ 2 / 2 : ℝ) : ℂ) := by
          have : I * I = -1 := Complex.I_mul_I
          calc I * ((z.im : ℂ) * I) * (μ : ℂ) - (v : ℂ) * ((z.im : ℂ) * I) ^ 2 / 2
            _ = (I * I) * (z.im : ℂ) * (μ : ℂ) - (v : ℂ) * ((z.im : ℂ) ^ 2 * (I * I)) / 2 := by ring
            _ = ((-z.im * μ + (v : ℝ) * z.im ^ 2 / 2 : ℝ) : ℂ) := by
                rw [this]; push_cast; ring
        have h_re_U : ∫ ω, (Real.exp (-z.im * U ω) : ℂ) ∂P =
            ((∫ ω, Real.exp (-z.im * U ω) ∂P : ℝ) : ℂ) :=
          Complex.ofRealCLM.integral_comp_comm (hU_exp (-z.im))
        have h_re_V : ∫ ω, (Real.exp (-z.im * V ω) : ℂ) ∂P =
            ((∫ ω, Real.exp (-z.im * V ω) ∂P : ℝ) : ℂ) :=
          Complex.ofRealCLM.integral_comp_comm (hV_exp (-z.im))
        rw [h_re_U, h_re_V, h_exp_c, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
          Complex.ofReal_re, Complex.ofReal_re] at h_re
        exact h_re
      have hV_pos : 0 < ∫ ω, Real.exp (-z.im * V ω) ∂P :=
        lt_of_lt_of_le (by positivity) (hφV_lower (-z.im))
      have hU_le : ∫ ω, Real.exp (-z.im * U ω) ∂P ≤
          2 * Real.exp (|z.im| * M - z.im * μ + (v : ℝ) * z.im ^ 2 / 2) := by
        have h_mul_le : (∫ ω, Real.exp (-z.im * U ω) ∂P) * ((1 / 2 : ℝ) * Real.exp (-|-z.im| * M)) ≤
            Real.exp (-z.im * μ + (v : ℝ) * z.im ^ 2 / 2) := by
          calc (∫ ω, Real.exp (-z.im * U ω) ∂P) * ((1 / 2 : ℝ) * Real.exp (-|-z.im| * M))
            _ ≤ (∫ ω, Real.exp (-z.im * U ω) ∂P) * (∫ ω, Real.exp (-z.im * V ω) ∂P) :=
                mul_le_mul_of_nonneg_left (hφV_lower (-z.im))
                  (integral_nonneg fun _ => (Real.exp_pos _).le)
            _ = Real.exp (-z.im * μ + (v : ℝ) * z.im ^ 2 / 2) := h_prod_real
        rw [abs_neg] at h_mul_le
        have h_pos_f : 0 < (1 / 2 : ℝ) * Real.exp (-|z.im| * M) := by positivity
        rw [← le_div_iff₀ h_pos_f] at h_mul_le
        refine h_mul_le.trans_eq ?_
        rw [div_eq_mul_inv, mul_inv, inv_div, div_one, ← Real.exp_neg,
          show -(-|z.im| * M) = |z.im| * M by ring, mul_left_comm, ← Real.exp_add]
        congr 2; ring
      have h_exp_g_le : Real.exp (g z).re ≤
          Real.exp (Real.log 2 + |z.im| * M - z.im * μ + (v : ℝ) * z.im ^ 2 / 2) := by
        rw [h_norm_exp]
        refine h_norm_le.trans (hU_le.trans_eq ?_)
        rw [show Real.log 2 + |z.im| * M - z.im * μ + (v : ℝ) * z.im ^ 2 / 2 =
          Real.log 2 + (|z.im| * M - z.im * μ + (v : ℝ) * z.im ^ 2 / 2) by ring,
          Real.exp_add (Real.log 2), Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      have h_re_le := Real.exp_le_exp.mp h_exp_g_le
      have him_le : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      have him_sq : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [← sq_abs z.im]
        exact pow_le_pow_left₀ (abs_nonneg _) him_le 2
      have h_lin_le : (|μ| + M) * ‖z‖ ≤ ‖z‖ ^ 2 + (|μ| + M) ^ 2 / 4 + 1 := by
        nlinarith [sq_nonneg (‖z‖ - (|μ| + M) / 2)]
      -- Actually let's just use `|z.im| ≤ ‖z‖ ≤ ‖z‖ ^ 2 + 1`!
      have h_norm_sq : ‖z‖ ≤ ‖z‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖z‖ - 1 / 2)]
      have h_zmu : -z.im * μ ≤ |μ| * ‖z‖ := by
        calc -z.im * μ ≤ |-z.im * μ| := le_abs_self _
          _ = |z.im| * |μ| := by rw [abs_mul, abs_neg]
          _ ≤ ‖z‖ * |μ| := mul_le_mul_of_nonneg_right him_le (abs_nonneg μ)
          _ = |μ| * ‖z‖ := mul_comm _ _
      calc (g z).re
        _ ≤ Real.log 2 + |z.im| * M - z.im * μ + (v : ℝ) * z.im ^ 2 / 2 := h_re_le
        _ ≤ Real.log 2 + ‖z‖ * M + |μ| * ‖z‖ + (v : ℝ) * ‖z‖ ^ 2 / 2 := by
            linarith [mul_le_mul_of_nonneg_right him_le hM0,
              mul_le_mul_of_nonneg_left him_sq (by positivity : 0 ≤ (v : ℝ) / 2)]
        _ = (v : ℝ) / 2 * ‖z‖ ^ 2 + (|μ| + M) * ‖z‖ + Real.log 2 := by ring
        _ ≤ (v : ℝ) / 2 * ‖z‖ ^ 2 + (|μ| + M) * (‖z‖ ^ 2 + 1) + Real.log 2 := by
            gcongr
        _ = ((v : ℝ) / 2 + (|μ| + M)) * ‖z‖ ^ 2 + (|μ| + M + Real.log 2) := by ring
    rcases h_g_re_le with ⟨A, B, hA, hB, h_re_le⟩
    have hg_quad := entire_quadratic_of_re_le_quadratic hg_diff hg0 hA hB h_re_le
    -- Determine coefficients `a₁ = deriv g 0` and `a₂ = iteratedDeriv 2 g 0 / 2`
    let a₁ : ℂ := deriv g 0
    let a₂ : ℂ := iteratedDeriv 2 g 0 / 2
    have hg_eq : ∀ z : ℂ, g z = a₁ * z + a₂ * z ^ 2 := hg_quad
    have h_conj_symm : ∀ t : ℝ, φ_U (-(t : ℂ)) = starRingEnd ℂ (φ_U (t : ℂ)) := by
      intro t
      dsimp [φ_U]
      have h_cont : Integrable (fun ω => Complex.exp (I * (t : ℂ) * (U ω : ℂ))) P :=
        Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω => by
          rw [Complex.norm_exp, show (I * (t : ℂ) * (U ω : ℂ)).re = 0 by simp [Complex.mul_re],
            Real.exp_zero])
      change _ = Complex.conjCLE (∫ ω, Complex.exp (I * (t : ℂ) * (U ω : ℂ)) ∂P)
      rw [← Complex.conjCLE.integral_comp_comm]
      congr 1; ext ω
      simp only [Complex.conjCLE_apply, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal]
      congr 1; ring
    have h_exp_symm : ∀ t : ℝ,
        Complex.exp (-a₁ * (t : ℂ) + a₂ * (t : ℂ) ^ 2) =
        Complex.exp (starRingEnd ℂ a₁ * (t : ℂ) + starRingEnd ℂ a₂ * (t : ℂ) ^ 2) := by
      intro t
      have h1 := h_conj_symm t
      rw [← hg_exp (-(t : ℂ)), ← hg_exp (t : ℂ), hg_eq (-(t : ℂ)), hg_eq (t : ℂ),
        ← Complex.exp_conj] at h1
      convert h1 using 2
      · ring
      · simp only [map_add, map_mul, map_pow, Complex.conj_ofReal]
    -- Differentiate at `t = 0` twice or use `exp(u) = exp(v)`? Wait: `φ_U` is continuous, so `g(-t) - conj(g(t))` is `2πi k` constant!
    -- Even better: `(g(-t) - conj(g(t)))` is continuous in `t : ℝ` and takes values in `2πi ℤ`, and is `0` at `t = 0`!
    -- Therefore `g(-t) = conj(g(t))` for ALL `t : ℝ`!
    have h_g_symm : ∀ t : ℝ, -a₁ * (t : ℂ) + a₂ * (t : ℂ) ^ 2 =
        starRingEnd ℂ a₁ * (t : ℂ) + starRingEnd ℂ a₂ * (t : ℂ) ^ 2 := by
      let d : ℝ → ℂ := fun t => (-a₁ * (t : ℂ) + a₂ * (t : ℂ) ^ 2) -
        (starRingEnd ℂ a₁ * (t : ℂ) + starRingEnd ℂ a₂ * (t : ℂ) ^ 2)
      have hd_cont : Continuous d := by fun_prop
      have hd_exp : ∀ t : ℝ, Complex.exp (d t) = 1 := fun t => by
        dsimp [d]
        rw [Complex.exp_sub, h_exp_symm t, div_self (Complex.exp_ne_zero _)]
      have hd_zero : d 0 = 0 := by simp [d]
      have hd_discrete : ∀ t : ℝ, d t = 0 := by
        -- `t ↦ exp(d t / ...)` or `d t ∈ 2πi ℤ` which is discrete (`(d t).im / (2π) ∈ ℤ` and `(d t).re = 0`)!
        have h_im_int : Continuous (fun t : ℝ => (d t).im / (2 * π)) := by fun_prop
        have h_val_int : ∀ t : ℝ, ∃ k : ℤ, (d t).im / (2 * π) = (k : ℝ) := by
          intro t
          obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hd_exp t)
          refine ⟨k, ?_⟩
          have him := congrArg Complex.im hk
          simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
            add_zero, zero_mul, sub_zero, intCast_re, intCast_im, zero_add] at him
          rw [him]
          simp only [show Complex.re 2 = 2 from rfl]
          field_simp [Real.pi_ne_zero]
        have h_const_im : ∀ t : ℝ, (d t).im / (2 * π) = (d 0).im / (2 * π) := by
          intro t
          have h_sub : (fun s : ℝ => (d s).im / (2 * π)) '' Set.univ ⊆ Set.range (Int.cast : ℤ → ℝ) := by
            rintro _ ⟨s, _, rfl⟩
            obtain ⟨k, hk⟩ := h_val_int s
            exact ⟨k, hk.symm⟩
          have h_conn : IsPreconnected ((fun s : ℝ => (d s).im / (2 * π)) '' Set.univ) :=
            isPreconnected_univ.image _ h_im_int.continuousOn
          exact (Set.countable_range (Int.cast : ℤ → ℝ)).isTotallyDisconnected _ h_sub h_conn
            (Set.mem_image_of_mem _ (Set.mem_univ t))
            (Set.mem_image_of_mem _ (Set.mem_univ 0))
        intro t
        have h_re0 : (d t).re = 0 := by
          have hns : Real.exp (d t).re = 1 := by
            simpa [Complex.norm_exp] using congrArg norm (hd_exp t)
          rwa [Real.exp_eq_one_iff] at hns
        have h_im0 : (d t).im = 0 := by
          have := h_const_im t
          rw [hd_zero, Complex.zero_im, zero_div] at this
          exact (div_eq_zero_iff.mp this).resolve_right (by positivity)
        exact Complex.ext h_re0 h_im0
      intro t
      exact sub_eq_zero.mp (hd_discrete t)
    have ha1_im : -a₁ = starRingEnd ℂ a₁ := by
      have h1 := h_g_symm 1
      have h2 := h_g_symm (-1)
      push_cast at h1 h2
      linear_combination (h1 - h2) / 2
    have ha2_re : a₂ = starRingEnd ℂ a₂ := by
      have h1 := h_g_symm 1
      have h2 := h_g_symm (-1)
      push_cast at h1 h2
      linear_combination (h1 + h2) / 2
    let μ_U : ℝ := a₁.im
    have ha1_eq : a₁ = (μ_U : ℂ) * I := by
      have ha1_re : a₁.re = 0 := by
        have := congrArg Complex.re ha1_im
        simp only [Complex.neg_re, Complex.conj_re] at this
        linarith
      apply Complex.ext <;> simp [μ_U, ha1_re]
    have ha2_im0 : a₂.im = 0 := by
      have := congrArg Complex.im ha2_re
      simp only [Complex.conj_im] at this
      linarith
    have ha2_nonpos : a₂.re ≤ 0 := by
      by_contra h_pos
      rw [not_le] at h_pos
      have h1 : ‖φ_U (1 : ℂ)‖ ≤ 1 := by
        calc ‖φ_U (1 : ℂ)‖
          _ ≤ ∫ _ω : Ω, (1 : ℝ) ∂P := by
              refine norm_integral_le_integral_norm _ |>.trans ?_
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                (integrable_const 1) (ae_of_all _ fun ω => ?_)
              dsimp only
              rw [Complex.norm_exp, show (I * 1 * (U ω : ℂ)).re = 0 by simp [Complex.mul_re],
                Real.exp_zero]
          _ = 1 := by simp
      rw [← hg_exp 1, hg_eq 1, Complex.norm_exp] at h1
      have h_re_1 : (a₁ * 1 + a₂ * 1 ^ 2).re = a₂.re := by
        rw [ha1_eq]; simp
      rw [h_re_1, Real.exp_le_one_iff] at h1
      linarith
    let v_U : ℝ≥0 := Real.toNNReal (-2 * a₂.re)
    have ha2_eq : a₂ = -((v_U : ℂ) / 2) := by
      have hv : (v_U : ℝ) = -2 * a₂.re := Real.coe_toNNReal _ (by linarith)
      apply Complex.ext
      · simp [hv]; ring
      · simp [ha2_im0]
    refine ⟨μ_U, v_U, Measure.ext_of_charFun (funext fun t => ?_)⟩
    have hU_cf : charFun (P.map U) t = φ_U (t : ℂ) := by
      dsimp [φ_U]
      rw [charFun_apply_real, integral_map hU_meas.aemeasurable (by fun_prop)]
      congr 1; ext ω; congr 1; ring
    rw [hU_cf, ← hg_exp t, hg_eq t, ha1_eq, ha2_eq, charFun_gaussianReal]
    congr 1; ring
  have ⟨hX_exp, hY_exp⟩ : (∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) P) ∧
      (∀ t : ℝ, Integrable (fun ω => Real.exp (t * Y ω)) P) :=
    ⟨fun t => (integrable_exp_mul_of_indep_sum hX_meas hY_meas hindep hsum t).1,
     fun t => (integrable_exp_mul_of_indep_sum hX_meas hY_meas hindep hsum t).2⟩
  refine ⟨h_single hX_meas hY_meas hindep hX_exp hY_exp hsum, ?_⟩
  have hsum' : P.map (fun ω => Y ω + X ω) = gaussianReal μ v := by
    simpa only [add_comm] using hsum
  exact h_single hY_meas hX_meas hindep.symm hY_exp hX_exp hsum'

end CramerDecomposition
