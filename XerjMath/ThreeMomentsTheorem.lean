/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem of Three Moments (Clapeyron's Equation)

This file formalizes Clapeyron's Theorem of Three Moments (Q7782348) for a continuous
Euler-Bernoulli beam on two adjacent spans.

## Main Results

* `ThreeMomentsTheorem.three_moments_theorem`: Clapeyron's general equation relating the
  bending moments `M_A, M_B, M_C` at three consecutive supports, the span lengths `L₁, L₂`,
  flexural rigidities `EI₁, EI₂`, simple-span load bending moments `M₀₁, M₀₂`, and support
  settlements `y_A, y_B, y_C`.
* `ThreeMomentsTheorem.three_moments_udl`: specialization to uniformly distributed loads
  `q₁, q₂`, where `M₀₁ x = q₁ * x * (L₁ - x) / 2` and `M₀₂ x = q₂ * x * (L₂ - x) / 2`.
-/

public section

namespace ThreeMomentsTheorem

section Helpers

private lemma integral_poly_left (L M_A M_B : ℝ) (hL : L ≠ 0) :
    ∫ x in (0 : ℝ)..L, x * (M_A * (1 - x / L) + M_B * (x / L)) =
      M_A * L ^ 2 / 6 + M_B * L ^ 2 / 3 := by
  let F : ℝ → ℝ := fun x => M_A * (x ^ 2 / 2 - x ^ 3 / (3 * L)) + M_B * (x ^ 3 / (3 * L))
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt F (x * (M_A * (1 - x / L) + M_B * (x / L))) x := by
    intro x _
    have hd1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x ^ 3 / (3 * L)) (x - x ^ 2 / L) x := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
        simpa using ((hasDerivAt_pow 2 x).div_const 2)
      have h2 : HasDerivAt (fun x : ℝ => x ^ 3 / (3 * L)) (x ^ 2 / L) x := by
        have h3 := (hasDerivAt_pow 3 x).div_const (3 * L)
        convert h3 using 1
        norm_num
        field_simp [hL]
      convert h1.sub h2 using 1
    have hd2 : HasDerivAt (fun x : ℝ => x ^ 3 / (3 * L)) (x ^ 2 / L) x := by
      have h3 := (hasDerivAt_pow 3 x).div_const (3 * L)
      convert h3 using 1
      norm_num
      field_simp [hL]
    have hsum := (hd1.const_mul M_A).add (hd2.const_mul M_B)
    convert hsum using 1
    field_simp [hL]
  have hint : IntervalIntegrable (fun x => x * (M_A * (1 - x / L) + M_B * (x / L)))
      MeasureTheory.volume 0 L :=
    Continuous.intervalIntegrable (by fun_prop) 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [F]
  field_simp [hL]
  ring

private lemma integral_poly_right (L M_B M_C : ℝ) (hL : L ≠ 0) :
    ∫ x in (0 : ℝ)..L, (L - x) * (M_B * (1 - x / L) + M_C * (x / L)) =
      M_B * L ^ 2 / 3 + M_C * L ^ 2 / 6 := by
  let F : ℝ → ℝ := fun x =>
    M_B * (L * x - x ^ 2 + x ^ 3 / (3 * L)) + M_C * (x ^ 2 / 2 - x ^ 3 / (3 * L))
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt F ((L - x) * (M_B * (1 - x / L) + M_C * (x / L))) x := by
    intro x _
    have hd1 : HasDerivAt (fun x : ℝ => L * x - x ^ 2 + x ^ 3 / (3 * L))
        (L - 2 * x + x ^ 2 / L) x := by
      have h1 : HasDerivAt (fun x : ℝ => L * x) L x := by simpa using (hasDerivAt_id x).const_mul L
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / (3 * L)) (x ^ 2 / L) x := by
        have h := (hasDerivAt_pow 3 x).div_const (3 * L)
        convert h using 1
        norm_num
        field_simp [hL]
      exact (h1.sub h2).add h3
    have hd2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x ^ 3 / (3 * L)) (x - x ^ 2 / L) x := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
        simpa using ((hasDerivAt_pow 2 x).div_const 2)
      have h2 : HasDerivAt (fun x : ℝ => x ^ 3 / (3 * L)) (x ^ 2 / L) x := by
        have h := (hasDerivAt_pow 3 x).div_const (3 * L)
        convert h using 1
        norm_num
        field_simp [hL]
      convert h1.sub h2 using 1
    have hsum := (hd1.const_mul M_B).add (hd2.const_mul M_C)
    convert hsum using 1
    field_simp [hL]
    ring
  have hint : IntervalIntegrable (fun x => (L - x) * (M_B * (1 - x / L) + M_C * (x / L)))
      MeasureTheory.volume 0 L :=
    Continuous.intervalIntegrable (by fun_prop) 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [F]
  field_simp [hL]
  ring

private lemma integral_udl_left (L q : ℝ) :
    ∫ x in (0 : ℝ)..L, x * (q * x * (L - x) / 2) = q * L ^ 4 / 24 := by
  let F : ℝ → ℝ := fun x => q * (L * x ^ 3 / 6 - x ^ 4 / 8)
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) L, HasDerivAt F (x * (q * x * (L - x) / 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => L * x ^ 3 / 6) (L * x ^ 2 / 2) x := by
      have h := ((hasDerivAt_pow 3 x).const_mul L).div_const 6
      convert h using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ => x ^ 4 / 8) (x ^ 3 / 2) x := by
      have h := (hasDerivAt_pow 4 x).div_const 8
      convert h using 1
      ring
    convert ((h1.sub h2).const_mul q) using 1
    ring
  have hint : IntervalIntegrable (fun x => x * (q * x * (L - x) / 2))
      MeasureTheory.volume 0 L :=
    Continuous.intervalIntegrable (by fun_prop) 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [F]
  ring

private lemma integral_udl_right (L q : ℝ) :
    ∫ x in (0 : ℝ)..L, (L - x) * (q * x * (L - x) / 2) = q * L ^ 4 / 24 := by
  let F : ℝ → ℝ := fun x => q * (L ^ 2 * x ^ 2 / 4 - L * x ^ 3 / 3 + x ^ 4 / 8)
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) L, HasDerivAt F ((L - x) * (q * x * (L - x) / 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => L ^ 2 * x ^ 2 / 4) (L ^ 2 * x / 2) x := by
      have h := ((hasDerivAt_pow 2 x).const_mul (L ^ 2)).div_const 4
      convert h using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ => L * x ^ 3 / 3) (L * x ^ 2) x := by
      have h := ((hasDerivAt_pow 3 x).const_mul L).div_const 3
      convert h using 1
      ring
    have h3 : HasDerivAt (fun x : ℝ => x ^ 4 / 8) (x ^ 3 / 2) x := by
      have h := (hasDerivAt_pow 4 x).div_const 8
      convert h using 1
      ring
    convert (((h1.sub h2).add h3).const_mul q) using 1
    ring
  have hint : IntervalIntegrable (fun x => (L - x) * (q * x * (L - x) / 2))
      MeasureTheory.volume 0 L :=
    Continuous.intervalIntegrable (by fun_prop) 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [F]
  ring

end Helpers

/-- **Clapeyron's Theorem of Three Moments** (Q7782348): for a continuous Euler-Bernoulli
beam on two adjacent spans `[0, L₁]` and `[0, L₂]` (`L₁, L₂ > 0`) with flexural rigidities
`EI₁, EI₂ > 0`, support moments `M_A, M_B, M_C`, simple-span load moments `M₀₁, M₀₂`,
support deflections `y_A, y_B, y_C`, and continuous slope `w₁' L₁ = w₂' 0`,
`M_A * (L₁ / EI₁) + 2 * M_B * (L₁ / EI₁ + L₂ / EI₂) + M_C * (L₂ / EI₂) + 6 * ((∫ x in 0..L₁, x * M₀₁ x) / (EI₁ * L₁) + (∫ x in 0..L₂, (L₂ - x) * M₀₂ x) / (EI₂ * L₂)) = 6 * ((y_A - y_B) / L₁ + (y_C - y_B) / L₂)`. -/
public theorem three_moments_theorem
    {L₁ L₂ EI₁ EI₂ M_A M_B M_C y_A y_B y_C : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hEI₁ : 0 < EI₁) (hEI₂ : 0 < EI₂)
    {M₀₁ M₀₂ w₁ w₁' w₂ w₂' : ℝ → ℝ}
    (hM₀₁ : ContinuousOn M₀₁ (Set.Icc 0 L₁))
    (hM₀₂ : ContinuousOn M₀₂ (Set.Icc 0 L₂))
    (hw₁ : ∀ x ∈ Set.Icc 0 L₁, HasDerivAt w₁ (w₁' x) x ∧
      HasDerivAt w₁' ((M_A * (1 - x / L₁) + M_B * (x / L₁) + M₀₁ x) / EI₁) x)
    (hw₂ : ∀ x ∈ Set.Icc 0 L₂, HasDerivAt w₂ (w₂' x) x ∧
      HasDerivAt w₂' ((M_B * (1 - x / L₂) + M_C * (x / L₂) + M₀₂ x) / EI₂) x)
    (hyA : w₁ 0 = y_A) (hyB₁ : w₁ L₁ = y_B) (hyB₂ : w₂ 0 = y_B) (hyC : w₂ L₂ = y_C)
    (hslope : w₁' L₁ = w₂' 0) :
    M_A * (L₁ / EI₁) + 2 * M_B * (L₁ / EI₁ + L₂ / EI₂) + M_C * (L₂ / EI₂) +
      6 * ((∫ x in (0 : ℝ)..L₁, x * M₀₁ x) / (EI₁ * L₁) +
           (∫ x in (0 : ℝ)..L₂, (L₂ - x) * M₀₂ x) / (EI₂ * L₂)) =
      6 * ((y_A - y_B) / L₁ + (y_C - y_B) / L₂) := by
  have hL₁_ne : L₁ ≠ 0 := ne_of_gt hL₁
  have hL₂_ne : L₂ ≠ 0 := ne_of_gt hL₂
  have hEI₁_ne : EI₁ ≠ 0 := ne_of_gt hEI₁
  have hEI₂_ne : EI₂ ≠ 0 := ne_of_gt hEI₂
  -- Span 1: F₁(x) = x * w₁'(x) - w₁(x) has derivative x * w₁''(x)
  have hspan1 : ∫ x in (0 : ℝ)..L₁,
      x * ((M_A * (1 - x / L₁) + M_B * (x / L₁) + M₀₁ x) / EI₁) =
      L₁ * w₁' L₁ + (y_A - y_B) := by
    let F₁ : ℝ → ℝ := fun x => x * w₁' x - w₁ x
    have hF₁ : ∀ x ∈ Set.uIcc (0 : ℝ) L₁,
        HasDerivAt F₁ (x * ((M_A * (1 - x / L₁) + M_B * (x / L₁) + M₀₁ x) / EI₁)) x := by
      intro x hx
      rw [Set.uIcc_of_le (le_of_lt hL₁)] at hx
      obtain ⟨hd1, hd2⟩ := hw₁ x hx
      have hmul := (hasDerivAt_id x).mul hd2
      convert hmul.sub hd1 using 1
      · ext t; simp [F₁]
      · dsimp; ring
    have hint1 : IntervalIntegrable
        (fun x => x * ((M_A * (1 - x / L₁) + M_B * (x / L₁) + M₀₁ x) / EI₁))
        MeasureTheory.volume 0 L₁ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt hL₁)]
      refine ContinuousOn.integrableOn_Icc ?_
      have hcont_poly : ContinuousOn (fun x => M_A * (1 - x / L₁) + M_B * (x / L₁)) (Set.Icc 0 L₁) :=
        Continuous.continuousOn (by fun_prop)
      exact continuousOn_id.mul ((hcont_poly.add hM₀₁).div_const EI₁)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF₁ hint1]
    simp only [F₁, zero_mul, zero_sub, hyA, hyB₁]
    ring
  -- Span 2: F₂(x) = (L₂ - x) * w₂'(x) + w₂(x) has derivative (L₂ - x) * w₂''(x)
  have hspan2 : ∫ x in (0 : ℝ)..L₂,
      (L₂ - x) * ((M_B * (1 - x / L₂) + M_C * (x / L₂) + M₀₂ x) / EI₂) =
      (y_C - y_B) - L₂ * w₂' 0 := by
    let F₂ : ℝ → ℝ := fun x => (L₂ - x) * w₂' x + w₂ x
    have hF₂ : ∀ x ∈ Set.uIcc (0 : ℝ) L₂,
        HasDerivAt F₂ ((L₂ - x) * ((M_B * (1 - x / L₂) + M_C * (x / L₂) + M₀₂ x) / EI₂)) x := by
      intro x hx
      rw [Set.uIcc_of_le (le_of_lt hL₂)] at hx
      obtain ⟨hd1, hd2⟩ := hw₂ x hx
      have hL2x : HasDerivAt (fun x : ℝ => L₂ - x) (-1) x := by
        convert (hasDerivAt_const x L₂).sub (hasDerivAt_id x) using 1
        · rfl
        · norm_num
      have hmul := hL2x.mul hd2
      convert hmul.add hd1 using 1
      ring
    have hint2 : IntervalIntegrable
        (fun x => (L₂ - x) * ((M_B * (1 - x / L₂) + M_C * (x / L₂) + M₀₂ x) / EI₂))
        MeasureTheory.volume 0 L₂ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt hL₂)]
      refine ContinuousOn.integrableOn_Icc ?_
      have hcont_poly : ContinuousOn (fun x => M_B * (1 - x / L₂) + M_C * (x / L₂)) (Set.Icc 0 L₂) :=
        Continuous.continuousOn (by fun_prop)
      exact (continuousOn_const.sub continuousOn_id).mul ((hcont_poly.add hM₀₂).div_const EI₂)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF₂ hint2]
    simp only [F₂, sub_self, zero_mul, zero_add, sub_zero, hyB₂, hyC]
    ring
  -- Split integrals into polynomial + M₀ᵢ parts
  have hint_p1 : IntervalIntegrable (fun x => x * (M_A * (1 - x / L₁) + M_B * (x / L₁)))
      MeasureTheory.volume 0 L₁ := Continuous.intervalIntegrable (by fun_prop) 0 L₁
  have hint_m1 : IntervalIntegrable (fun x => x * M₀₁ x) MeasureTheory.volume 0 L₁ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt hL₁)]
    exact (continuousOn_id.mul hM₀₁).integrableOn_Icc
  have hsplit1 : ∫ x in (0 : ℝ)..L₁,
      x * ((M_A * (1 - x / L₁) + M_B * (x / L₁) + M₀₁ x) / EI₁) =
      (M_A * L₁ ^ 2 / 6 + M_B * L₁ ^ 2 / 3 + ∫ x in (0 : ℝ)..L₁, x * M₀₁ x) / EI₁ := by
    have hfun : (fun x => x * ((M_A * (1 - x / L₁) + M_B * (x / L₁) + M₀₁ x) / EI₁)) =
        fun x => (x * (M_A * (1 - x / L₁) + M_B * (x / L₁)) + x * M₀₁ x) / EI₁ := by
      ext x; ring
    rw [hfun, intervalIntegral.integral_div, intervalIntegral.integral_add hint_p1 hint_m1,
      integral_poly_left L₁ M_A M_B hL₁_ne]
  have hint_p2 : IntervalIntegrable (fun x => (L₂ - x) * (M_B * (1 - x / L₂) + M_C * (x / L₂)))
      MeasureTheory.volume 0 L₂ := Continuous.intervalIntegrable (by fun_prop) 0 L₂
  have hint_m2 : IntervalIntegrable (fun x => (L₂ - x) * M₀₂ x) MeasureTheory.volume 0 L₂ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt hL₂)]
    exact ((continuousOn_const.sub continuousOn_id).mul hM₀₂).integrableOn_Icc
  have hsplit2 : ∫ x in (0 : ℝ)..L₂,
      (L₂ - x) * ((M_B * (1 - x / L₂) + M_C * (x / L₂) + M₀₂ x) / EI₂) =
      (M_B * L₂ ^ 2 / 3 + M_C * L₂ ^ 2 / 6 + ∫ x in (0 : ℝ)..L₂, (L₂ - x) * M₀₂ x) / EI₂ := by
    have hfun : (fun x => (L₂ - x) * ((M_B * (1 - x / L₂) + M_C * (x / L₂) + M₀₂ x) / EI₂)) =
        fun x => ((L₂ - x) * (M_B * (1 - x / L₂) + M_C * (x / L₂)) + (L₂ - x) * M₀₂ x) / EI₂ := by
      ext x; ring
    rw [hfun, intervalIntegral.integral_div, intervalIntegral.integral_add hint_p2 hint_m2,
      integral_poly_right L₂ M_B M_C hL₂_ne]
  rw [hsplit1] at hspan1
  rw [hsplit2] at hspan2
  -- Eliminate w₁' L₁ = w₂' 0
  have hw1_eq : w₁' L₁ =
      (M_A * L₁ ^ 2 / 6 + M_B * L₁ ^ 2 / 3 + ∫ x in (0 : ℝ)..L₁, x * M₀₁ x) / (EI₁ * L₁) -
        (y_A - y_B) / L₁ := by
    field_simp [hL₁_ne, hEI₁_ne] at hspan1 ⊢
    linarith [hspan1]
  have hw2_eq : w₂' 0 =
      (y_C - y_B) / L₂ -
        (M_B * L₂ ^ 2 / 3 + M_C * L₂ ^ 2 / 6 + ∫ x in (0 : ℝ)..L₂, (L₂ - x) * M₀₂ x) / (EI₂ * L₂) := by
    field_simp [hL₂_ne, hEI₂_ne] at hspan2 ⊢
    linarith [hspan2]
  have hcomb : (M_A * L₁ ^ 2 / 6 + M_B * L₁ ^ 2 / 3 + ∫ x in (0 : ℝ)..L₁, x * M₀₁ x) / (EI₁ * L₁) -
      (y_A - y_B) / L₁ =
      (y_C - y_B) / L₂ -
      (M_B * L₂ ^ 2 / 3 + M_C * L₂ ^ 2 / 6 + ∫ x in (0 : ℝ)..L₂, (L₂ - x) * M₀₂ x) / (EI₂ * L₂) := by
    rw [← hw1_eq, ← hw2_eq, hslope]
  field_simp [hL₁_ne, hL₂_ne, hEI₁_ne, hEI₂_ne] at hcomb ⊢
  linarith

/-- Uniformly distributed load (`q₁, q₂`) specialization of **Clapeyron's Theorem of Three Moments**
(Q7782348), where `M₀₁ x = q₁ * x * (L₁ - x) / 2` and `M₀₂ x = q₂ * x * (L₂ - x) / 2`. -/
public theorem three_moments_udl
    {L₁ L₂ EI₁ EI₂ M_A M_B M_C y_A y_B y_C q₁ q₂ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hEI₁ : 0 < EI₁) (hEI₂ : 0 < EI₂)
    {w₁ w₁' w₂ w₂' : ℝ → ℝ}
    (hw₁ : ∀ x ∈ Set.Icc 0 L₁, HasDerivAt w₁ (w₁' x) x ∧
      HasDerivAt w₁' ((M_A * (1 - x / L₁) + M_B * (x / L₁) + q₁ * x * (L₁ - x) / 2) / EI₁) x)
    (hw₂ : ∀ x ∈ Set.Icc 0 L₂, HasDerivAt w₂ (w₂' x) x ∧
      HasDerivAt w₂' ((M_B * (1 - x / L₂) + M_C * (x / L₂) + q₂ * x * (L₂ - x) / 2) / EI₂) x)
    (hyA : w₁ 0 = y_A) (hyB₁ : w₁ L₁ = y_B) (hyB₂ : w₂ 0 = y_B) (hyC : w₂ L₂ = y_C)
    (hslope : w₁' L₁ = w₂' 0) :
    M_A * (L₁ / EI₁) + 2 * M_B * (L₁ / EI₁ + L₂ / EI₂) + M_C * (L₂ / EI₂) +
      q₁ * L₁ ^ 3 / (4 * EI₁) + q₂ * L₂ ^ 3 / (4 * EI₂) =
      6 * ((y_A - y_B) / L₁ + (y_C - y_B) / L₂) := by
  have h := three_moments_theorem hL₁ hL₂ hEI₁ hEI₂
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
    hw₁ hw₂ hyA hyB₁ hyB₂ hyC hslope
  rw [integral_udl_left, integral_udl_right] at h
  have hL₁_ne : L₁ ≠ 0 := ne_of_gt hL₁
  have hL₂_ne : L₂ ≠ 0 := ne_of_gt hL₂
  have hEI₁_ne : EI₁ ≠ 0 := ne_of_gt hEI₁
  have hEI₂_ne : EI₂ ≠ 0 := ne_of_gt hEI₂
  field_simp [hL₁_ne, hL₂_ne, hEI₁_ne, hEI₂_ne] at h ⊢
  linarith

end ThreeMomentsTheorem
