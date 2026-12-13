/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib

/-!
# Kutta-Joukowski Theorem

This file formalizes the **Kutta-Joukowski lift theorem** (`Q1752988`) of 2D potential
aerodynamics via complex contour integration (`circleIntegral`):

1. **Complex potential flow (`PotentialFlow`)**:
   a steady 2D incompressible irrotational inviscid flow outside a disk `‖z‖ > R` with
   complex velocity `w(z) = V_inf + i Γ / (2 π z) + g(z)`, where `w` is analytic on
   `{z | R < ‖z‖}` and the remainder `g(z)` satisfies `‖g z‖ ≤ C / ‖z‖ ^ 2` for large `‖z‖`.
2. **Circulation (`circulation_eq`)**:
   around any circle `C(0, r)` with `r > R`, `∮ z in C(0, r), w z = -Γ`.
3. **Blasius force integral (`blasius_integral_eq`)**:
   around any circle `C(0, r)` with `r > R`, `∮ z in C(0, r), (w z) ^ 2 = -2 * V_inf * Γ`.
4. **Kutta-Joukowski Lift Theorem (`kutta_joukowski`, `kutta_joukowski_real`,
   `kutta_joukowski_perp`)**:
   - Complex Blasius force `F_x - i F_y = (i ρ / 2) * ∮ (w z)^2 dz = -i ρ V_inf Γ`.
   - For real freestream velocity `V_inf = U : ℝ`, drag vanishes (`F_x = 0`) and lift equals
     `F_y = ρ * U * Γ`.
   - In general, the force vector `(F_x, F_y)` is perpendicular to the freestream velocity
     `conj V_inf` and has magnitude `|ρ * Γ| * ‖V_inf‖`.
-/

public section

namespace KuttaJoukowski

open Complex Metric

/-- A steady 2D incompressible irrotational inviscid flow outside `closedBall 0 R` with
freestream complex velocity `V_inf`, circulation `Γ`, and `O(1 / z^2)` remainder `g`. -/
structure PotentialFlow where
  R : ℝ
  hR : 0 < R
  V_inf : ℂ
  Γ : ℝ
  w : ℂ → ℂ
  g : ℂ → ℂ
  hw_diff : DifferentiableOn ℂ w { z : ℂ | R < ‖z‖ }
  hw_eq : ∀ z : ℂ, R < ‖z‖ →
    w z = V_inf + (Complex.I * Γ / (2 * Real.pi)) * z⁻¹ + g z
  C : ℝ
  hC : 0 ≤ C
  R₀ : ℝ
  hR₀ : R < R₀
  hg_bound : ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖g z‖ ≤ C / ‖z‖ ^ 2

/-- The Blasius complex force `F_x - i F_y = (i ρ / 2) * ∮ z in C(0, r), (w z) ^ 2`. -/
noncomputable def blasiusForce (ρ : ℝ) (w : ℂ → ℂ) (r : ℝ) : ℂ :=
  (Complex.I * ρ / 2) * ∮ z in C(0, r), (w z) ^ 2

/-- Circle integral of `z⁻¹` on `C(0, r)` for `r > 0` equals `2 * π * I`. -/
private theorem circleIntegral_inv_eq {r : ℝ} (hr : 0 < r) :
    (∮ z in C(0, r), z⁻¹) = 2 * Real.pi * Complex.I := by
  have hmem : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  simpa using circleIntegral.integral_sub_inv_of_mem_ball hmem

/-- Circle integral of `z ^ n` on `C(0, r)` for `n ≠ -1` equals `0`. -/
private theorem circleIntegral_zpow_eq_zero {n : ℤ} (hn : n ≠ -1) (r : ℝ) :
    (∮ z in C(0, r), z ^ n) = 0 := by
  simpa using circleIntegral.integral_sub_zpow_of_ne hn 0 0 r

/-- Circle integral of a constant on `C(0, r)` equals `0`. -/
private theorem circleIntegral_const_eq_zero (c : ℂ) (r : ℝ) :
    (∮ _z in C(0, r), c) = 0 := by
  have h := circleIntegral_zpow_eq_zero (n := 0) (by decide) r
  simp only [zpow_zero] at h
  have hmul : (∮ _z in C(0, r), c) = ∮ _z in C(0, r), c * 1 := by simp
  rw [hmul, circleIntegral.integral_const_mul, h, mul_zero]

/-- **Complex Circulation Theorem**: for any `r > F.R`,
`∮ z in C(0, r), F.w z = -F.Γ`. -/
theorem circulation_eq (F : PotentialFlow) {r : ℝ} (hr : F.R < r) :
    (∮ z in C(0, r), F.w z) = -(F.Γ : ℂ) := by
  have hinv : ∀ r₁ r₂ : ℝ, F.R < r₁ → r₁ ≤ r₂ →
      (∮ z in C(0, r₂), F.w z) = ∮ z in C(0, r₁), F.w z := by
    intro r₁ r₂ hr₁ hle
    refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
      (lt_trans F.hR hr₁) hle Set.countable_empty ?_ ?_
    · refine F.hw_diff.continuousOn.mono fun z hz => ?_
      simp only [Set.mem_sdiff, mem_closedBall, dist_zero_right, mem_ball, not_lt] at hz
      exact lt_of_lt_of_le hr₁ hz.2
    · intro z hz
      simp only [Set.mem_sdiff, Set.sdiff_empty, mem_ball, dist_zero_right, mem_closedBall,
        not_le] at hz
      exact F.hw_diff.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds
        (lt_trans hr₁ hz.2))
  have hlim : ∀ ε : ℝ, 0 < ε → ‖(∮ z in C(0, r), F.w z) - (-(F.Γ : ℂ))‖ ≤ ε := by
    intro ε hε
    let R₁ := max F.R₀ (max r ((2 * Real.pi * F.C) / ε + 1))
    have hR₁_gt_R : F.R < R₁ := lt_of_lt_of_le F.hR₀ (le_max_left _ _)
    have hR₁_ge_R₀ : F.R₀ ≤ R₁ := le_max_left _ _
    have hR₁_ge_r : r ≤ R₁ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hR₁_pos : 0 < R₁ := lt_trans F.hR hR₁_gt_R
    have heq_r : (∮ z in C(0, r), F.w z) = ∮ z in C(0, R₁), F.w z :=
      (hinv r R₁ hr hR₁_ge_r).symm
    have hg_cont : ContinuousOn F.g (sphere (0 : ℂ) R₁) := by
      have h1 : ContinuousOn (fun z => F.w z -
          (F.V_inf + (Complex.I * F.Γ / (2 * Real.pi)) * z⁻¹)) (sphere (0 : ℂ) R₁) := by
        refine (F.hw_diff.continuousOn.mono ?_).sub (continuousOn_const.add
          (continuousOn_const.mul (continuousOn_inv₀.mono ?_)))
        · intro z hz
          rw [mem_sphere_iff_norm, sub_zero] at hz
          change F.R < ‖z‖
          linarith
        · intro z hz
          rw [mem_sphere_iff_norm, sub_zero] at hz
          intro hz0
          rw [hz0, norm_zero] at hz
          linarith
      refine h1.congr fun z hz => ?_
      rw [mem_sphere_iff_norm, sub_zero] at hz
      have hRw := F.hw_eq z (by linarith)
      dsimp only
      rw [hRw]
      ring
    have hg_int : CircleIntegrable F.g 0 R₁ := hg_cont.circleIntegrable hR₁_pos.le
    have h0_int : CircleIntegrable (fun _ : ℂ => F.V_inf) 0 R₁ :=
      continuousOn_const.circleIntegrable hR₁_pos.le
    have h1_int : CircleIntegrable (fun z : ℂ => (Complex.I * F.Γ / (2 * Real.pi)) * z⁻¹) 0 R₁ := by
      refine (continuousOn_const.mul (continuousOn_inv₀.mono fun z hz => ?_)).circleIntegrable
        hR₁_pos.le
      intro hz0; rw [hz0, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith
    have hw_split : (∮ z in C(0, R₁), F.w z) =
        (∮ z in C(0, R₁), F.V_inf) +
        (∮ z in C(0, R₁), (Complex.I * F.Γ / (2 * Real.pi)) * z⁻¹) +
        (∮ z in C(0, R₁), F.g z) := by
      have hcongr : (∮ z in C(0, R₁), F.w z) =
          ∮ z in C(0, R₁), (F.V_inf + (Complex.I * F.Γ / (2 * Real.pi)) * z⁻¹ + F.g z) := by
        refine circleIntegral.integral_congr hR₁_pos.le fun z hz => ?_
        rw [mem_sphere_iff_norm, sub_zero] at hz
        exact F.hw_eq z (by linarith)
      rw [hcongr]
      have hadd1 := circleIntegral.integral_add (h0_int.add h1_int) hg_int
      have hadd2 := circleIntegral.integral_add h0_int h1_int
      simpa [Pi.add_apply] using hadd1.trans (congrArg (· + _) hadd2)
    have hmain : (∮ z in C(0, R₁), F.V_inf) +
        (∮ z in C(0, R₁), (Complex.I * F.Γ / (2 * Real.pi)) * z⁻¹) = -(F.Γ : ℂ) := by
      rw [circleIntegral_const_eq_zero, zero_add, circleIntegral.integral_const_mul,
        circleIntegral_inv_eq hR₁_pos]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      calc (Complex.I * F.Γ / (2 * Real.pi)) * (2 * Real.pi * Complex.I)
          = (Complex.I * Complex.I) * F.Γ * ((2 * Real.pi : ℂ) / (2 * Real.pi)) := by ring
        _ = (-1) * F.Γ * 1 := by rw [Complex.I_mul_I, div_self (mul_ne_zero two_ne_zero hpi)]
        _ = -(F.Γ : ℂ) := by ring
    rw [heq_r, hw_split, hmain, add_sub_cancel_left]
    have hnorm : ‖∮ z in C(0, R₁), F.g z‖ ≤ 2 * Real.pi * R₁ * (F.C / R₁ ^ 2) :=
      circleIntegral.norm_integral_le_of_norm_le_const hR₁_pos.le (fun z hz => by
        rw [mem_sphere_iff_norm, sub_zero] at hz
        have hbound := F.hg_bound z (by linarith)
        rwa [hz] at hbound)
    have hle_eps : 2 * Real.pi * R₁ * (F.C / R₁ ^ 2) ≤ ε := by
      have hboundR : (2 * Real.pi * F.C) / ε + 1 ≤ R₁ :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hprod : 2 * Real.pi * F.C ≤ ε * R₁ := by
        have h1 : (2 * Real.pi * F.C) / ε ≤ R₁ := by linarith
        exact (div_le_iff₀ hε).mp h1 |>.trans_eq (mul_comm R₁ ε)
      calc 2 * Real.pi * R₁ * (F.C / R₁ ^ 2)
          = (2 * Real.pi * F.C) / R₁ := by field_simp
        _ ≤ (ε * R₁) / R₁ := div_le_div_of_nonneg_right hprod hR₁_pos.le
        _ = ε := mul_div_cancel_right₀ ε hR₁_pos.ne'
    linarith [hnorm, hle_eps]
  by_contra hne
  have hpos : 0 < ‖(∮ z in C(0, r), F.w z) - (-(F.Γ : ℂ))‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have := hlim (‖(∮ z in C(0, r), F.w z) - (-(F.Γ : ℂ))‖ / 2) (half_pos hpos)
  linarith

/-- **Blasius Force Integral**: for any `r > F.R`,
`∮ z in C(0, r), (F.w z) ^ 2 = -2 * F.V_inf * F.Γ`. -/
theorem blasius_integral_eq (F : PotentialFlow) {r : ℝ} (hr : F.R < r) :
    (∮ z in C(0, r), (F.w z) ^ 2) = -2 * F.V_inf * (F.Γ : ℂ) := by
  have hinv : ∀ r₁ r₂ : ℝ, F.R < r₁ → r₁ ≤ r₂ →
      (∮ z in C(0, r₂), (F.w z) ^ 2) = ∮ z in C(0, r₁), (F.w z) ^ 2 := by
    intro r₁ r₂ hr₁ hle
    refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
      (lt_trans F.hR hr₁) hle Set.countable_empty ?_ ?_
    · refine (F.hw_diff.pow 2).continuousOn.mono fun z hz => ?_
      simp only [Set.mem_sdiff, mem_closedBall, dist_zero_right, mem_ball, not_lt] at hz
      exact lt_of_lt_of_le hr₁ hz.2
    · intro z hz
      simp only [Set.mem_sdiff, Set.sdiff_empty, mem_ball, dist_zero_right, mem_closedBall,
        not_le] at hz
      exact (F.hw_diff.pow 2).differentiableAt
        ((isOpen_lt continuous_const continuous_norm).mem_nhds (lt_trans hr₁ hz.2))
  let a : ℂ := Complex.I * F.Γ / (2 * Real.pi)
  let C' : ℝ := 2 * (‖F.V_inf‖ + ‖a‖ / F.R₀) * F.C + F.C ^ 2 / F.R₀ ^ 2
  have hC'_nonneg : 0 ≤ C' := by
    have hR₀_pos : 0 < F.R₀ := lt_trans F.hR F.hR₀
    have hC := F.hC
    dsimp [C']
    positivity
  have hlim : ∀ ε : ℝ, 0 < ε →
      ‖(∮ z in C(0, r), (F.w z) ^ 2) - (-2 * F.V_inf * (F.Γ : ℂ))‖ ≤ ε := by
    intro ε hε
    let R₁ := max F.R₀ (max r ((2 * Real.pi * C') / ε + 1))
    have hR₁_gt_R : F.R < R₁ := lt_of_lt_of_le F.hR₀ (le_max_left _ _)
    have hR₁_ge_R₀ : F.R₀ ≤ R₁ := le_max_left _ _
    have hR₁_ge_r : r ≤ R₁ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hR₁_pos : 0 < R₁ := lt_trans F.hR hR₁_gt_R
    have hR₀_pos : 0 < F.R₀ := lt_trans F.hR F.hR₀
    have heq_r : (∮ z in C(0, r), (F.w z) ^ 2) = ∮ z in C(0, R₁), (F.w z) ^ 2 :=
      (hinv r R₁ hr hR₁_ge_r).symm
    let rem : ℂ → ℂ := fun z => 2 * (F.V_inf + a * z⁻¹) * F.g z + (F.g z) ^ 2
    have hrem_cont : ContinuousOn rem (sphere (0 : ℂ) R₁) := by
      have hg_cont : ContinuousOn F.g (sphere (0 : ℂ) R₁) := by
        have h1 : ContinuousOn (fun z => F.w z - (F.V_inf + a * z⁻¹)) (sphere (0 : ℂ) R₁) := by
          refine (F.hw_diff.continuousOn.mono ?_).sub (continuousOn_const.add
            (continuousOn_const.mul (continuousOn_inv₀.mono ?_)))
          · intro z hz; rw [mem_sphere_iff_norm, sub_zero] at hz; change F.R < ‖z‖; linarith
          · intro z hz hz0; rw [hz0, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith
        refine h1.congr fun z hz => ?_
        rw [mem_sphere_iff_norm, sub_zero] at hz
        dsimp only
        rw [F.hw_eq z (by linarith)]; ring
      have hinv_cont : ContinuousOn (fun z : ℂ => z⁻¹) (sphere (0 : ℂ) R₁) :=
        continuousOn_inv₀.mono fun z hz hz0 => by
          rw [hz0, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith
      have h1 : ContinuousOn (fun z => 2 * (F.V_inf + a * z⁻¹) * F.g z) (sphere (0 : ℂ) R₁) :=
        (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul hinv_cont))).mul
          hg_cont
      exact h1.add (hg_cont.pow 2)
    have hrem_int : CircleIntegrable rem 0 R₁ := hrem_cont.circleIntegrable hR₁_pos.le
    have h0_int : CircleIntegrable (fun _ : ℂ => F.V_inf ^ 2) 0 R₁ :=
      continuousOn_const.circleIntegrable hR₁_pos.le
    have h1_int : CircleIntegrable (fun z : ℂ => (2 * F.V_inf * a) * z⁻¹) 0 R₁ := by
      refine (continuousOn_const.mul (continuousOn_inv₀.mono fun z hz => ?_)).circleIntegrable
        hR₁_pos.le
      intro hz0; rw [hz0, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith
    have h2_int : CircleIntegrable (fun z : ℂ => a ^ 2 * z ^ (-2 : ℤ)) 0 R₁ := by
      refine (continuousOn_const.mul ((continuousOn_zpow₀ (-2)).mono fun z hz => ?_)).circleIntegrable
        hR₁_pos.le
      intro hz0; rw [hz0, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith
    have hw_split : (∮ z in C(0, R₁), (F.w z) ^ 2) =
        (∮ z in C(0, R₁), F.V_inf ^ 2) +
        (∮ z in C(0, R₁), (2 * F.V_inf * a) * z⁻¹) +
        (∮ z in C(0, R₁), a ^ 2 * z ^ (-2 : ℤ)) +
        (∮ z in C(0, R₁), rem z) := by
      have hcongr : (∮ z in C(0, R₁), (F.w z) ^ 2) =
          ∮ z in C(0, R₁), (F.V_inf ^ 2 + (2 * F.V_inf * a) * z⁻¹ +
            a ^ 2 * z ^ (-2 : ℤ) + rem z) := by
        refine circleIntegral.integral_congr hR₁_pos.le fun z hz => ?_
        rw [mem_sphere_iff_norm, sub_zero] at hz
        rw [F.hw_eq z (by linarith)]
        have hz_ne : z ≠ 0 := by intro hz0; rw [hz0, norm_zero] at hz; linarith
        have hz2 : z ^ (-2 : ℤ) = (z⁻¹) ^ 2 := by rw [zpow_neg, inv_pow]; norm_cast
        dsimp [a, rem]
        rw [hz2]
        ring
      rw [hcongr]
      have hadd1 := circleIntegral.integral_add ((h0_int.add h1_int).add h2_int) hrem_int
      have hadd2 := circleIntegral.integral_add (h0_int.add h1_int) h2_int
      have hadd3 := circleIntegral.integral_add h0_int h1_int
      simpa [Pi.add_apply] using
        hadd1.trans (congrArg (· + _) (hadd2.trans (congrArg (· + _) hadd3)))
    have hmain : (∮ z in C(0, R₁), F.V_inf ^ 2) +
        (∮ z in C(0, R₁), (2 * F.V_inf * a) * z⁻¹) +
        (∮ z in C(0, R₁), a ^ 2 * z ^ (-2 : ℤ)) = -2 * F.V_inf * (F.Γ : ℂ) := by
      rw [circleIntegral_const_eq_zero, zero_add,
        circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
        circleIntegral_inv_eq hR₁_pos,
        circleIntegral_zpow_eq_zero (n := (-2 : ℤ)) (by decide), mul_zero, add_zero]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      dsimp [a]
      calc (2 * F.V_inf * (Complex.I * F.Γ / (2 * Real.pi))) * (2 * Real.pi * Complex.I)
          = 2 * F.V_inf * F.Γ * (Complex.I * Complex.I) * ((2 * Real.pi : ℂ) / (2 * Real.pi)) := by
            ring
        _ = 2 * F.V_inf * F.Γ * (-1) * 1 := by
            rw [Complex.I_mul_I, div_self (mul_ne_zero two_ne_zero hpi)]
        _ = -2 * F.V_inf * (F.Γ : ℂ) := by ring
    rw [heq_r, hw_split, hmain, add_sub_cancel_left]
    have hnorm : ‖∮ z in C(0, R₁), rem z‖ ≤ 2 * Real.pi * R₁ * (C' / R₁ ^ 2) :=
      circleIntegral.norm_integral_le_of_norm_le_const hR₁_pos.le (fun z hz => by
      rw [mem_sphere_iff_norm, sub_zero] at hz
      have hzg : ‖F.g z‖ ≤ F.C / R₁ ^ 2 := by simpa [hz] using F.hg_bound z (by linarith)
      have hz_inv : ‖z⁻¹‖ ≤ 1 / F.R₀ := by
        rw [norm_inv, hz, one_div]
        exact inv_anti₀ hR₀_pos hR₁_ge_R₀
      have hz_sum : ‖F.V_inf + a * z⁻¹‖ ≤ ‖F.V_inf‖ + ‖a‖ / F.R₀ := by
        calc ‖F.V_inf + a * z⁻¹‖ ≤ ‖F.V_inf‖ + ‖a * z⁻¹‖ := norm_add_le _ _
          _ = ‖F.V_inf‖ + ‖a‖ * ‖z⁻¹‖ := by rw [norm_mul]
          _ ≤ ‖F.V_inf‖ + ‖a‖ * (1 / F.R₀) := by gcongr
          _ = ‖F.V_inf‖ + ‖a‖ / F.R₀ := by rw [mul_one_div]
      have hC := F.hC
      have hg2 : ‖F.g z‖ ^ 2 ≤ (F.C ^ 2 / F.R₀ ^ 2) / R₁ ^ 2 := by
        have h1 : ‖F.g z‖ ^ 2 ≤ (F.C / R₁ ^ 2) ^ 2 := by gcongr
        calc ‖F.g z‖ ^ 2 ≤ (F.C / R₁ ^ 2) ^ 2 := h1
          _ = (F.C ^ 2 / R₁ ^ 2) / R₁ ^ 2 := by ring
          _ ≤ (F.C ^ 2 / F.R₀ ^ 2) / R₁ ^ 2 := by gcongr
      calc ‖rem z‖ ≤ ‖2 * (F.V_inf + a * z⁻¹) * F.g z‖ + ‖(F.g z) ^ 2‖ := norm_add_le _ _
        _ = 2 * ‖F.V_inf + a * z⁻¹‖ * ‖F.g z‖ + ‖F.g z‖ ^ 2 := by
            rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
        _ ≤ 2 * (‖F.V_inf‖ + ‖a‖ / F.R₀) * (F.C / R₁ ^ 2) + (F.C ^ 2 / F.R₀ ^ 2) / R₁ ^ 2 := by
            gcongr
        _ = C' / R₁ ^ 2 := by dsimp [C']; ring)
    have hle_eps : 2 * Real.pi * R₁ * (C' / R₁ ^ 2) ≤ ε := by
      have hboundR : (2 * Real.pi * C') / ε + 1 ≤ R₁ :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hprod : 2 * Real.pi * C' ≤ ε * R₁ := by
        have h1 : (2 * Real.pi * C') / ε ≤ R₁ := by linarith
        exact (div_le_iff₀ hε).mp h1 |>.trans_eq (mul_comm R₁ ε)
      calc 2 * Real.pi * R₁ * (C' / R₁ ^ 2)
          = (2 * Real.pi * C') / R₁ := by field_simp
        _ ≤ (ε * R₁) / R₁ := div_le_div_of_nonneg_right hprod hR₁_pos.le
        _ = ε := mul_div_cancel_right₀ ε hR₁_pos.ne'
    linarith [hnorm, hle_eps]
  by_contra hne
  have hpos : 0 < ‖(∮ z in C(0, r), (F.w z) ^ 2) - (-2 * F.V_inf * (F.Γ : ℂ))‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have := hlim (‖(∮ z in C(0, r), (F.w z) ^ 2) - (-2 * F.V_inf * (F.Γ : ℂ))‖ / 2) (half_pos hpos)
  linarith

/-- **Kutta-Joukowski Lift Theorem**: for any `r > F.R` and fluid density `ρ : ℝ`,
the Blasius complex force satisfies `F_x - i F_y = -i ρ V_inf Γ`. -/
theorem kutta_joukowski (F : PotentialFlow) (ρ : ℝ) {r : ℝ} (hr : F.R < r) :
    blasiusForce ρ F.w r = -Complex.I * ρ * F.V_inf * F.Γ := by
  rw [blasiusForce, blasius_integral_eq F hr]
  ring

/-- **Kutta-Joukowski Lift Theorem (Real Freestream Velocity)**:
when `F.V_inf = (U : ℂ)` (`U : ℝ`), drag vanishes (`F_x = 0`) and lift equals
`F_y = ρ * U * Γ`. -/
theorem kutta_joukowski_real (F : PotentialFlow) (ρ U : ℝ)
    (hV : F.V_inf = (U : ℂ)) {r : ℝ} (hr : F.R < r) :
    (blasiusForce ρ F.w r).re = 0 ∧ -(blasiusForce ρ F.w r).im = ρ * U * F.Γ := by
  rw [kutta_joukowski F ρ hr, hV]
  constructor
  · simp [mul_assoc]
  · simp [mul_assoc]

/-- **Perpendicularity and Magnitude of Kutta-Joukowski Force**:
the physical force vector `F_vec = starRingEnd ℂ (blasiusForce ρ F.w r)` is orthogonal
to the freestream velocity vector `V_vec = starRingEnd ℂ F.V_inf` and has magnitude
`|ρ * F.Γ| * ‖F.V_inf‖`. -/
theorem kutta_joukowski_perp (F : PotentialFlow) (ρ : ℝ) {r : ℝ} (hr : F.R < r) :
    let F_vec := starRingEnd ℂ (blasiusForce ρ F.w r)
    let V_vec := starRingEnd ℂ F.V_inf
    (F_vec * starRingEnd ℂ V_vec).re = 0 ∧
      ‖F_vec‖ = |ρ * F.Γ| * ‖F.V_inf‖ := by
  intro F_vec V_vec
  have hKJ := kutta_joukowski F ρ hr
  constructor
  · dsimp [F_vec, V_vec]
    rw [hKJ]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg,
      starRingEnd_self_apply]
    have heq : (Complex.I * ↑ρ * starRingEnd ℂ F.V_inf * ↑F.Γ) * F.V_inf =
        ((ρ * F.Γ * ‖F.V_inf‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
      have hnorm : starRingEnd ℂ F.V_inf * F.V_inf = ((‖F.V_inf‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul']
        push_cast
        rfl
      calc (Complex.I * ↑ρ * starRingEnd ℂ F.V_inf * ↑F.Γ) * F.V_inf
          = ↑ρ * ↑F.Γ * (starRingEnd ℂ F.V_inf * F.V_inf) * Complex.I := by ring
        _ = ↑ρ * ↑F.Γ * ((‖F.V_inf‖ ^ 2 : ℝ) : ℂ) * Complex.I := by rw [hnorm]
        _ = ((ρ * F.Γ * ‖F.V_inf‖ ^ 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq]
    simp [-Complex.ofReal_pow]
  · dsimp [F_vec]
    rw [Complex.norm_conj, hKJ]
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_mul]
    ring

end KuttaJoukowski

end
