/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Helmholtz's Theorem (Classical Mechanics / 1D Action Adiabatic Invariance)

This file formalizes Helmholtz's theorem on the adiabatic invariance of the 1D phase-space
action `I(E, λ) = 2 * ∫ q in q₁..q₂, √(2 * (E - V(q, λ)))` under quasi-static parameter
variations, together with the interior Leibniz differentiation rules and the explicit
harmonic oscillator verification `I(E, ω) = 2π E / ω`.

## Main definitions

* `HelmholtzClassical.action`: `I(E, λ) = 2 * ∫ q in q₁..q₂, √(2 * (E - V(q, λ)))`.
* `HelmholtzClassical.period`: `T(E, λ) = 2 * ∫ q in q₁..q₂, 1 / √(2 * (E - V(q, λ)))`.
* `HelmholtzClassical.timeAvg`: `⟨∂V/∂λ⟩_T = (2 * ∫ q in q₁..q₂, ∂_λ V / √(2(E - V))) / T`.

## Main results

* `HelmholtzClassical.interior_deriv_action_E` and `HelmholtzClassical.interior_deriv_action_lam`:
  Leibniz differentiation under the integral sign on any interior compact subinterval `[a, b]`
  where `V(q, λ) < E`.
* `HelmholtzClassical.helmholtz_deriv_zero` and `HelmholtzClassical.helmholtz_action_const`:
  along any quasi-static variation `E(λ)` with `dE/dλ = ⟨∂V/∂λ⟩_T`, `d/dλ I(E(λ), λ) = 0`
  and `I(E(λ), λ)` is constant.
* `HelmholtzClassical.harmonic_action_eq`, `HelmholtzClassical.harmonic_period_eq`,
  `HelmholtzClassical.harmonic_timeAvg_eq`, and `HelmholtzClassical.harmonic_helmholtz_const`:
  explicit verification for the 1D harmonic oscillator `V(q, ω) = ½ ω² q²`.
-/

@[expose] public section

namespace HelmholtzClassical

noncomputable section

open MeasureTheory Real Set Filter Topology Metric
open scoped Interval

/-- Phase-space action `I(E, λ) = 2 * ∫ q in q₁(E, λ)..q₂(E, λ), √(2 * (E - V(q, λ)))`. -/
def action (V : ℝ → ℝ → ℝ) (q₁ q₂ : ℝ → ℝ → ℝ) (E lam : ℝ) : ℝ :=
  2 * ∫ q in q₁ E lam..q₂ E lam, √(2 * (E - V q lam))

/-- Oscillation period `T(E, λ) = 2 * ∫ q in q₁(E, λ)..q₂(E, λ), (√(2 * (E - V(q, λ))))⁻¹`. -/
def period (V : ℝ → ℝ → ℝ) (q₁ q₂ : ℝ → ℝ → ℝ) (E lam : ℝ) : ℝ :=
  2 * ∫ q in q₁ E lam..q₂ E lam, (√(2 * (E - V q lam)))⁻¹

/-- Time average of `∂V/∂λ` over one oscillation period:
`⟨∂V/∂λ⟩_T = (2 * ∫ q in q₁..q₂, dV_dlam(q, λ) / √(2 * (E - V(q, λ)))) / T(E, λ)`. -/
def timeAvg (V dV_dlam : ℝ → ℝ → ℝ) (q₁ q₂ : ℝ → ℝ → ℝ) (E lam : ℝ) : ℝ :=
  (2 * ∫ q in q₁ E lam..q₂ E lam, dV_dlam q lam / √(2 * (E - V q lam))) / period V q₁ q₂ E lam

/-- Interior Leibniz rule with respect to energy `E` on a subinterval `[a, b]` where
`V q lam < E` for all `q ∈ [a, b]`. -/
theorem interior_deriv_action_E {V : ℝ → ℝ → ℝ} {a b E lam : ℝ} (hab : a ≤ b)
    (hV_cont : ContinuousOn (fun q => V q lam) (Icc a b))
    (hV_lt : ∀ q ∈ Icc a b, V q lam < E) :
    HasDerivAt (fun e => 2 * ∫ q in a..b, √(2 * (e - V q lam)))
      (2 * ∫ q in a..b, (√(2 * (E - V q lam)))⁻¹) E := by
  have h_gap_pos : ∃ δ > 0, ∀ q ∈ Icc a b, δ ≤ E - V q lam := by
    by_cases h_ne : (Icc a b).Nonempty
    · obtain ⟨q₀, hq₀, hmin⟩ := isCompact_Icc.exists_isMinOn h_ne
        (continuousOn_const.sub hV_cont)
      refine ⟨E - V q₀ lam, sub_pos.mpr (hV_lt q₀ hq₀), fun q hq => hmin hq⟩
    · exact ⟨1, one_pos, fun q hq => absurd ⟨q, hq⟩ h_ne⟩
  rcases h_gap_pos with ⟨δ, hδ_pos, hδ⟩
  let r := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  let s := ball E r
  have hs : s ∈ 𝓝 E := Metric.ball_mem_nhds E hr_pos
  have h_pos_s : ∀ e ∈ s, ∀ q ∈ Icc a b, r ≤ e - V q lam := by
    intro e he q hq
    have hdist : |e - E| < r := by simpa [s, Metric.mem_ball, Real.dist_eq] using he
    have hdist1 : -r < e - E := (abs_lt.mp hdist).1
    have hq_le := hδ q hq
    dsimp [r] at hdist1 ⊢
    linarith
  let F : ℝ → ℝ → ℝ := fun e q => √(2 * (e - V q lam))
  let F' : ℝ → ℝ → ℝ := fun e q => (√(2 * (e - V q lam)))⁻¹
  have h_uIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hF_meas : ∀ᶠ e in 𝓝 E, AEStronglyMeasurable (F e) (volume.restrict (Ι a b)) := by
    filter_upwards [hs] with e _
    have hcont : ContinuousOn (F e) (uIcc a b) := by
      rw [h_uIcc]
      exact ContinuousOn.sqrt (continuousOn_const.mul (continuousOn_const.sub hV_cont))
    rw [uIoc_of_le hab]
    exact (hcont.intervalIntegrable (μ := volume)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F E) volume a b := by
    have hcont : ContinuousOn (F E) (uIcc a b) := by
      rw [h_uIcc]
      exact ContinuousOn.sqrt (continuousOn_const.mul (continuousOn_const.sub hV_cont))
    exact hcont.intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (F' E) (volume.restrict (Ι a b)) := by
    have hcont : ContinuousOn (F' E) (uIcc a b) := by
      rw [h_uIcc]
      exact ContinuousOn.inv₀
        (ContinuousOn.sqrt (continuousOn_const.mul (continuousOn_const.sub hV_cont)))
        fun q hq => Real.sqrt_ne_zero'.mpr (by linarith [hδ q hq])
    rw [uIoc_of_le hab]
    exact (hcont.intervalIntegrable (μ := volume)).aestronglyMeasurable
  have h_bound : ∀ᵐ q ∂volume, q ∈ Ι a b → ∀ e ∈ s, ‖F' e q‖ ≤ (√(2 * r))⁻¹ := by
    refine ae_of_all _ fun q hq e he => ?_
    rw [uIoc_of_le hab] at hq
    have hq_icc : q ∈ Icc a b := Set.Ioc_subset_Icc_self hq
    have h_le : √(2 * r) ≤ √(2 * (e - V q lam)) :=
      Real.sqrt_le_sqrt (by linarith [h_pos_s e he q hq_icc])
    have h_pos_r : 0 < √(2 * r) := Real.sqrt_pos.mpr (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact inv_anti₀ h_pos_r h_le
  have h_diff : ∀ᵐ q ∂volume, q ∈ Ι a b → ∀ e ∈ s, HasDerivAt (fun x => F x q) (F' e q) e := by
    refine ae_of_all _ fun q hq e he => ?_
    rw [uIoc_of_le hab] at hq
    have hq_icc : q ∈ Icc a b := Set.Ioc_subset_Icc_self hq
    have h_in_pos : 0 < 2 * (e - V q lam) := by linarith [h_pos_s e he q hq_icc]
    have h_lin : HasDerivAt (fun x => 2 * (x - V q lam)) 2 e := by
      simpa using ((hasDerivAt_id e).sub_const (V q lam)).const_mul 2
    have h_sqrt := (Real.hasDerivAt_sqrt h_in_pos.ne').comp e h_lin
    exact h_sqrt.congr_deriv (by
      simp only [F']
      have hsq : √(2 * (e - V q lam)) ≠ 0 := Real.sqrt_ne_zero'.mpr h_in_pos
      field_simp [hsq])
  have h_main := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  exact h_main.const_mul 2

/-- Interior Leibniz rule with respect to the parameter `λ` on a subinterval `[a, b]` where
`E - V q l ≥ δ > 0` for `l` near `lam` and `q ∈ [a, b]`. -/
theorem interior_deriv_action_lam {V dV_dlam : ℝ → ℝ → ℝ} {a b E lam r δ : ℝ}
    (hab : a ≤ b) (hr_pos : 0 < r) (hδ_pos : 0 < δ)
    (hV_cont : ContinuousOn (fun p : ℝ × ℝ => V p.2 p.1) (ball lam r ×ˢ Icc a b))
    (hdV_cont : ContinuousOn (fun p : ℝ × ℝ => dV_dlam p.2 p.1) (ball lam r ×ˢ Icc a b))
    (hV_diff : ∀ l ∈ ball lam r, ∀ q ∈ Icc a b, HasDerivAt (fun x => V q x) (dV_dlam q l) l)
    (hV_gap : ∀ l ∈ ball lam r, ∀ q ∈ Icc a b, δ ≤ E - V q l) :
    HasDerivAt (fun l => 2 * ∫ q in a..b, √(2 * (E - V q l)))
      (-2 * ∫ q in a..b, dV_dlam q lam / √(2 * (E - V q lam))) lam := by
  let r' := min (r / 2) (1 / 2)
  have hr'_pos : 0 < r' := lt_min (half_pos hr_pos) (by norm_num)
  let s := ball lam r'
  have hs : s ∈ 𝓝 lam := Metric.ball_mem_nhds lam hr'_pos
  have hs_sub : s ⊆ ball lam r := fun l hl => by
    have : dist l lam < r' := Metric.mem_ball.mp hl
    exact Metric.mem_ball.mpr (lt_of_lt_of_le this (le_trans (min_le_left _ _) (half_lt_self hr_pos).le))
  have hcb_sub : closedBall lam r' ⊆ ball lam r := fun l hl => by
    have : dist l lam ≤ r' := Metric.mem_closedBall.mp hl
    exact Metric.mem_ball.mpr (lt_of_le_of_lt this (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)))
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ l ∈ closedBall lam r', ∀ q ∈ Icc a b, |dV_dlam q l| ≤ M := by
    by_cases h_ne : (Icc a b).Nonempty
    · have h_comp : IsCompact (closedBall lam r' ×ˢ Icc a b) :=
        (isCompact_closedBall lam r').prod isCompact_Icc
      have h_ne_prod : (closedBall lam r' ×ˢ Icc a b).Nonempty :=
        ⟨(lam, h_ne.some), Metric.mem_closedBall_self hr'_pos.le, h_ne.some_mem⟩
      have hdV_abs : ContinuousOn (fun p : ℝ × ℝ => |dV_dlam p.2 p.1|)
          (closedBall lam r' ×ˢ Icc a b) :=
        (hdV_cont.mono (Set.prod_mono hcb_sub Subset.rfl)).abs
      obtain ⟨p₀, _, hp₀⟩ := h_comp.exists_isMaxOn h_ne_prod hdV_abs
      exact ⟨|dV_dlam p₀.2 p₀.1|, fun l hl q hq => hp₀ (⟨hl, hq⟩ : (l, q) ∈ closedBall lam r' ×ˢ Icc a b)⟩
    · exact ⟨0, fun _ _ q hq => absurd ⟨q, hq⟩ h_ne⟩
  let F : ℝ → ℝ → ℝ := fun l q => √(2 * (E - V q l))
  let F' : ℝ → ℝ → ℝ := fun l q => -dV_dlam q l / √(2 * (E - V q l))
  have h_uIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hF_meas : ∀ᶠ l in 𝓝 lam, AEStronglyMeasurable (F l) (volume.restrict (Ι a b)) := by
    filter_upwards [hs] with l hl
    have hVl : ContinuousOn (fun q => V q l) (Icc a b) :=
      hV_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun q hq => ⟨hs_sub hl, hq⟩
    have hcont : ContinuousOn (F l) (uIcc a b) := by
      rw [h_uIcc]
      exact ContinuousOn.sqrt (continuousOn_const.mul (continuousOn_const.sub hVl))
    rw [uIoc_of_le hab]
    exact (hcont.intervalIntegrable (μ := volume)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F lam) volume a b := by
    have hVlam : ContinuousOn (fun q => V q lam) (Icc a b) :=
      hV_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun q hq => ⟨Metric.mem_ball_self hr_pos, hq⟩
    have hcont : ContinuousOn (F lam) (uIcc a b) := by
      rw [h_uIcc]
      exact ContinuousOn.sqrt (continuousOn_const.mul (continuousOn_const.sub hVlam))
    exact hcont.intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (F' lam) (volume.restrict (Ι a b)) := by
    have hVlam : ContinuousOn (fun q => V q lam) (Icc a b) :=
      hV_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun q hq => ⟨Metric.mem_ball_self hr_pos, hq⟩
    have hdVlam : ContinuousOn (fun q => dV_dlam q lam) (Icc a b) :=
      hdV_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun q hq => ⟨Metric.mem_ball_self hr_pos, hq⟩
    have hcont : ContinuousOn (F' lam) (uIcc a b) := by
      rw [h_uIcc]
      exact hdVlam.neg.div
        (ContinuousOn.sqrt (continuousOn_const.mul (continuousOn_const.sub hVlam)))
        fun q hq => Real.sqrt_ne_zero'.mpr (by linarith [hV_gap lam (Metric.mem_ball_self hr_pos) q hq])
    rw [uIoc_of_le hab]
    exact (hcont.intervalIntegrable (μ := volume)).aestronglyMeasurable
  have h_bound : ∀ᵐ q ∂volume, q ∈ Ι a b → ∀ l ∈ s, ‖F' l q‖ ≤ M / √(2 * δ) := by
    refine ae_of_all _ fun q hq l hl => ?_
    rw [uIoc_of_le hab] at hq
    have hq_icc : q ∈ Icc a b := Set.Ioc_subset_Icc_self hq
    have h_le : √(2 * δ) ≤ √(2 * (E - V q l)) :=
      Real.sqrt_le_sqrt (by linarith [hV_gap l (hs_sub hl) q hq_icc])
    have h_pos_d : 0 < √(2 * δ) := Real.sqrt_pos.mpr (by positivity)
    have hM_le := hM l (Metric.ball_subset_closedBall hl) q hq_icc
    rw [Real.norm_eq_abs]
    calc |F' l q| = |dV_dlam q l| / √(2 * (E - V q l)) := by
            simp only [F', abs_div, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ M / √(2 * δ) := div_le_div₀ (le_trans (abs_nonneg _) hM_le) hM_le h_pos_d h_le
  have h_diff : ∀ᵐ q ∂volume, q ∈ Ι a b → ∀ l ∈ s, HasDerivAt (fun x => F x q) (F' l q) l := by
    refine ae_of_all _ fun q hq l hl => ?_
    rw [uIoc_of_le hab] at hq
    have hq_icc : q ∈ Icc a b := Set.Ioc_subset_Icc_self hq
    have h_in_pos : 0 < 2 * (E - V q l) := by linarith [hV_gap l (hs_sub hl) q hq_icc]
    have h_lin : HasDerivAt (fun x => 2 * (E - V q x)) (-2 * dV_dlam q l) l := by
      have hv := (hV_diff l (hs_sub hl) q hq_icc).const_sub E
      simpa [mul_comm, mul_neg] using hv.const_mul 2
    have h_sqrt := (Real.hasDerivAt_sqrt h_in_pos.ne').comp l h_lin
    exact h_sqrt.congr_deriv (by
      simp only [F']
      have hsq : √(2 * (E - V q l)) ≠ 0 := Real.sqrt_ne_zero'.mpr h_in_pos
      field_simp [hsq])
  have h_main := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  have h2 := h_main.const_mul 2
  convert h2 using 1
  simp only [F', neg_div]
  rw [intervalIntegral.integral_neg]
  ring

/-- **Helmholtz's theorem (differentiation form)**: if `I(E, λ)` satisfies
`∂I/∂E = T(E, λ)` and `∂I/∂λ = -T(E, λ) * ⟨∂V/∂λ⟩_T`, and along a differentiable energy curve
`E(λ)` we have the quasi-static relation `dE/dλ = ⟨∂V/∂λ⟩_T`, then the total derivative
`d/dλ I(E(λ), λ) = 0`. -/
theorem helmholtz_deriv_zero {V dV_dlam : ℝ → ℝ → ℝ} {q₁ q₂ : ℝ → ℝ → ℝ}
    {E_of_lam : ℝ → ℝ} {lam : ℝ}
    (h_fderiv : HasFDerivAt (fun p : ℝ × ℝ => action V q₁ q₂ p.1 p.2)
      (period V q₁ q₂ (E_of_lam lam) lam • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (-period V q₁ q₂ (E_of_lam lam) lam * timeAvg V dV_dlam q₁ q₂ (E_of_lam lam) lam) •
         ContinuousLinearMap.snd ℝ ℝ ℝ)
      (E_of_lam lam, lam))
    (hE_deriv : HasDerivAt E_of_lam (timeAvg V dV_dlam q₁ q₂ (E_of_lam lam) lam) lam) :
    HasDerivAt (fun l => action V q₁ q₂ (E_of_lam l) l) 0 lam := by
  have h_curve : HasDerivAt (fun l => (E_of_lam l, l))
      (timeAvg V dV_dlam q₁ q₂ (E_of_lam lam) lam, 1) lam :=
    hE_deriv.prodMk (hasDerivAt_id lam)
  have h_comp : HasDerivAt (fun l => action V q₁ q₂ (E_of_lam l) l)
      ((period V q₁ q₂ (E_of_lam lam) lam • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (-period V q₁ q₂ (E_of_lam lam) lam * timeAvg V dV_dlam q₁ q₂ (E_of_lam lam) lam) •
         ContinuousLinearMap.snd ℝ ℝ ℝ)
        (timeAvg V dV_dlam q₁ q₂ (E_of_lam lam) lam, 1)) lam :=
    h_fderiv.comp_hasDerivAt (f := fun l => (E_of_lam l, l)) lam h_curve
  convert h_comp using 1
  simp

/-- **Helmholtz's theorem (adiabatic invariance)**: if `d/dλ I(E(λ), λ) = 0` for all `λ`,
then the action `I(E(λ), λ)` is constant along the quasi-static parameter variation. -/
theorem helmholtz_action_const {V dV_dlam : ℝ → ℝ → ℝ} {q₁ q₂ : ℝ → ℝ → ℝ}
    {E_of_lam : ℝ → ℝ}
    (h_fderiv : ∀ lam : ℝ, HasFDerivAt (fun p : ℝ × ℝ => action V q₁ q₂ p.1 p.2)
      (period V q₁ q₂ (E_of_lam lam) lam • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (-period V q₁ q₂ (E_of_lam lam) lam * timeAvg V dV_dlam q₁ q₂ (E_of_lam lam) lam) •
         ContinuousLinearMap.snd ℝ ℝ ℝ)
      (E_of_lam lam, lam))
    (hE_deriv : ∀ lam : ℝ, HasDerivAt E_of_lam (timeAvg V dV_dlam q₁ q₂ (E_of_lam lam) lam) lam)
    (lam₁ lam₂ : ℝ) :
    action V q₁ q₂ (E_of_lam lam₁) lam₁ = action V q₁ q₂ (E_of_lam lam₂) lam₂ := by
  refine is_const_of_deriv_eq_zero (f := fun l => action V q₁ q₂ (E_of_lam l) l)
    (fun l => ?_) (fun l => ?_) lam₁ lam₂
  · exact (helmholtz_deriv_zero (h_fderiv l) (hE_deriv l)).differentiableAt
  · exact (helmholtz_deriv_zero (h_fderiv l) (hE_deriv l)).deriv

section HarmonicOscillator

/-- Harmonic oscillator potential `V(q, ω) = ½ ω² q²`. -/
def harmonicPotential (q ω : ℝ) : ℝ := (1 / 2 : ℝ) * ω ^ 2 * q ^ 2

/-- Derivative of `harmonicPotential` with respect to `ω`: `∂V/∂ω = ω q²`. -/
def harmonicPotentialDeriv (q ω : ℝ) : ℝ := ω * q ^ 2

/-- Left turning point `q₁(E, ω) = -√(2 E) / ω`. -/
def harmonicQ₁ (E ω : ℝ) : ℝ := -√(2 * E) / ω

/-- Right turning point `q₂(E, ω) = √(2 E) / ω`. -/
def harmonicQ₂ (E ω : ℝ) : ℝ := √(2 * E) / ω

/-- Explicit action of the 1D harmonic oscillator: `I(E, ω) = 2π E / ω` for `E > 0, ω > 0`. -/
theorem harmonic_action_eq {E ω : ℝ} (hE : 0 < E) (hω : 0 < ω) :
    action harmonicPotential harmonicQ₁ harmonicQ₂ E ω = 2 * π * E / ω := by
  simp only [action, harmonicPotential, harmonicQ₁, harmonicQ₂]
  let A := √(2 * E) / ω
  have hA_pos : 0 < A := div_pos (Real.sqrt_pos.mpr (by positivity)) hω
  have hA_sq : ω ^ 2 * A ^ 2 = 2 * E := by
    dsimp [A]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hω.ne']
  have h_integrand : ∀ q : ℝ, √(2 * (E - 1 / 2 * ω ^ 2 * q ^ 2)) =
      √(2 * E) * √(1 - (q / A) ^ 2) := by
    intro q
    have h_alg : 2 * (E - 1 / 2 * ω ^ 2 * q ^ 2) = 2 * E * (1 - (q / A) ^ 2) := by
      have h_qA : 2 * E * (q / A) ^ 2 = ω ^ 2 * q ^ 2 := by
        dsimp [A]
        rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]
        field_simp [hω.ne', hE.ne']
      linarith
    rw [h_alg, Real.sqrt_mul (by positivity)]
  have h_sub : ∫ q in (-A)..A, √(1 - (q / A) ^ 2) = A * (π / 2) := by
    have h1 := intervalIntegral.integral_comp_div (fun x => √(1 - x ^ 2)) hA_pos.ne'
      (a := -A) (b := A)
    simp only [neg_div, div_self hA_pos.ne'] at h1
    rw [h1, integral_sqrt_one_sub_sq, smul_eq_mul]
  calc 2 * ∫ q in (-√(2 * E) / ω)..(√(2 * E) / ω), √(2 * (E - 1 / 2 * ω ^ 2 * q ^ 2))
      = 2 * ∫ q in (-A)..A, √(2 * E) * √(1 - (q / A) ^ 2) := by
          simp only [A, neg_div]
          congr 1
          refine intervalIntegral.integral_congr fun q _ => h_integrand q
    _ = 2 * (√(2 * E) * ∫ q in (-A)..A, √(1 - (q / A) ^ 2)) := by
          rw [intervalIntegral.integral_const_mul]
    _ = 2 * (√(2 * E) * (A * (π / 2))) := by rw [h_sub]
    _ = 2 * π * E / ω := by
          dsimp [A]
          field_simp [hω.ne']
          rw [Real.sq_sqrt (by positivity)]

/-- Explicit period of the 1D harmonic oscillator: `T(E, ω) = 2π / ω` for `E > 0, ω > 0`. -/
theorem harmonic_period_eq {E ω : ℝ} (hE : 0 < E) (hω : 0 < ω) :
    period harmonicPotential harmonicQ₁ harmonicQ₂ E ω = 2 * π / ω := by
  simp only [period, harmonicPotential, harmonicQ₁, harmonicQ₂]
  let A := √(2 * E) / ω
  have hA_pos : 0 < A := div_pos (Real.sqrt_pos.mpr (by positivity)) hω
  have h_integrand : ∀ q : ℝ, (√(2 * (E - 1 / 2 * ω ^ 2 * q ^ 2)))⁻¹ =
      (√(2 * E))⁻¹ * (√(1 - (q / A) ^ 2))⁻¹ := by
    intro q
    have h_alg : 2 * (E - 1 / 2 * ω ^ 2 * q ^ 2) = 2 * E * (1 - (q / A) ^ 2) := by
      have h_qA : 2 * E * (q / A) ^ 2 = ω ^ 2 * q ^ 2 := by
        dsimp [A]
        rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]
        field_simp [hω.ne', hE.ne']
      linarith
    rw [h_alg, Real.sqrt_mul (by positivity), mul_inv]
  have h_one_sub : ∫ x in (-1 : ℝ)..1, (√(1 - x ^ 2))⁻¹ = π := by
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
      continuous_arccos.neg.continuousOn
      (fun x hx => by
        have hx1 : x ≠ -1 := ne_of_gt hx.1
        have hx2 : x ≠ 1 := ne_of_lt hx.2
        simpa using (Real.hasDerivAt_arccos hx1 hx2).neg)
      Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv
    simp only [Real.sqrt_inv] at h_ftc
    rw [h_ftc]
    simp only [Pi.neg_apply, Real.arccos_one, Real.arccos_neg_one]
    ring
  have h_sub : ∫ q in (-A)..A, (√(1 - (q / A) ^ 2))⁻¹ = A * π := by
    have h1 := intervalIntegral.integral_comp_div (fun x => (√(1 - x ^ 2))⁻¹) hA_pos.ne'
      (a := -A) (b := A)
    simp only [neg_div, div_self hA_pos.ne'] at h1
    rw [h1, h_one_sub, smul_eq_mul]
  calc 2 * ∫ q in (-√(2 * E) / ω)..(√(2 * E) / ω), (√(2 * (E - 1 / 2 * ω ^ 2 * q ^ 2)))⁻¹
      = 2 * ∫ q in (-A)..A, (√(2 * E))⁻¹ * (√(1 - (q / A) ^ 2))⁻¹ := by
          simp only [A, neg_div]
          congr 1
          refine intervalIntegral.integral_congr fun q _ => h_integrand q
    _ = 2 * ((√(2 * E))⁻¹ * ∫ q in (-A)..A, (√(1 - (q / A) ^ 2))⁻¹) := by
          rw [intervalIntegral.integral_const_mul]
    _ = 2 * ((√(2 * E))⁻¹ * (A * π)) := by rw [h_sub]
    _ = 2 * π / ω := by
          dsimp [A]
          have hsq : √(2 * E) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
          field_simp [hω.ne', hsq]

/-- Explicit Helmholtz adiabatic invariance for the harmonic oscillator:
along `E(ω) = c * ω` (so `dE/dω = c = E/ω`), `I(E(ω), ω) = 2π c` is constant. -/
theorem harmonic_helmholtz_const {c : ℝ} (hc : 0 < c) {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) :
    action harmonicPotential harmonicQ₁ harmonicQ₂ (c * ω₁) ω₁ =
      action harmonicPotential harmonicQ₁ harmonicQ₂ (c * ω₂) ω₂ := by
  rw [harmonic_action_eq (mul_pos hc hω₁) hω₁, harmonic_action_eq (mul_pos hc hω₂) hω₂]
  field_simp [hω₁.ne', hω₂.ne']

end HarmonicOscillator

end

end HelmholtzClassical
