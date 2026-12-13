/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum Power Transfer Theorem

This file formalizes both the DC (resistive) and AC (complex impedance) versions of the
Maximum Power Transfer Theorem (Jacobi's law, Q17103352).

## Main Definitions & Results

* `MaximumPowerTheorem.dcPower`: power delivered to a resistive load `V^2 * R_L / (R_S + R_L)^2`.
* `MaximumPowerTheorem.maximum_power_dc_le`: `dcPower V R_S R_L ≤ V^2 / (4 * R_S)`.
* `MaximumPowerTheorem.maximum_power_dc_eq_iff`: equality holds iff `R_L = R_S` (for `V ≠ 0`).
* `MaximumPowerTheorem.dc_efficiency_at_match`: efficiency `R_L / (R_S + R_L)` equals `1 / 2` at `R_L = R_S`.
* `MaximumPowerTheorem.acPower`: active power `(‖V‖^2 / 2) * Z_L.re / ‖Z_S + Z_L‖^2`.
* `MaximumPowerTheorem.maximum_power_ac_le`: `acPower V Z_S Z_L ≤ ‖V‖^2 / (8 * Z_S.re)`.
* `MaximumPowerTheorem.maximum_power_ac_eq_iff`: equality holds iff `Z_L = star Z_S` (for `V ≠ 0`).
-/

public section

namespace MaximumPowerTheorem

/-- Power delivered to a resistive load `R_L` from a source with voltage `V` and
internal resistance `R_S`. -/
public noncomputable def dcPower (V R_S R_L : ℝ) : ℝ :=
  V ^ 2 * R_L / (R_S + R_L) ^ 2

/-- **Maximum Power Transfer Theorem (DC inequality)** (Q17103352): for `R_S > 0` and
`R_L ≥ 0`, `dcPower V R_S R_L ≤ V^2 / (4 * R_S)`. -/
public theorem maximum_power_dc_le (V : ℝ) {R_S R_L : ℝ} (hRS : 0 < R_S) (hRL : 0 ≤ R_L) :
    dcPower V R_S R_L ≤ V ^ 2 / (4 * R_S) := by
  have hsum : 0 < R_S + R_L := by linarith
  have hdiff : V ^ 2 / (4 * R_S) - dcPower V R_S R_L =
      V ^ 2 * (R_S - R_L) ^ 2 / (4 * R_S * (R_S + R_L) ^ 2) := by
    rw [dcPower]
    field_simp [ne_of_gt hRS, ne_of_gt hsum]
    ring
  have hnonneg : 0 ≤ V ^ 2 / (4 * R_S) - dcPower V R_S R_L := by
    rw [hdiff]
    positivity
  linarith

/-- **Maximum Power Transfer Theorem (DC equality condition)** (Q17103352): for `V ≠ 0`,
`R_S > 0`, and `R_L ≥ 0`, `dcPower V R_S R_L = V^2 / (4 * R_S)` if and only if `R_L = R_S`. -/
public theorem maximum_power_dc_eq_iff {V R_S R_L : ℝ} (hV : V ≠ 0)
    (hRS : 0 < R_S) (hRL : 0 ≤ R_L) :
    dcPower V R_S R_L = V ^ 2 / (4 * R_S) ↔ R_L = R_S := by
  have hsum : 0 < R_S + R_L := by linarith
  have hdiff : V ^ 2 / (4 * R_S) - dcPower V R_S R_L =
      V ^ 2 * (R_S - R_L) ^ 2 / (4 * R_S * (R_S + R_L) ^ 2) := by
    rw [dcPower]
    field_simp [ne_of_gt hRS, ne_of_gt hsum]
    ring
  have hden : 4 * R_S * (R_S + R_L) ^ 2 ≠ 0 := by positivity
  constructor
  · intro heq
    have h0 : V ^ 2 * (R_S - R_L) ^ 2 / (4 * R_S * (R_S + R_L) ^ 2) = 0 := by
      rw [← hdiff, heq, sub_self]
    rw [div_eq_zero_iff] at h0
    rcases h0 with hnum | hden0
    · rcases mul_eq_zero.mp hnum with hV2 | hsq
      · exact absurd (sq_eq_zero_iff.mp hV2) hV
      · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)).symm
    · exact absurd hden0 hden
  · rintro rfl
    have h0 : V ^ 2 / (4 * R_L) - dcPower V R_L R_L = 0 := by
      rw [hdiff]
      simp
    linarith

/-- At maximum power transfer (`R_L = R_S > 0`), the power transfer efficiency
`R_L / (R_S + R_L)` equals `1 / 2`. -/
public theorem dc_efficiency_at_match {R_S : ℝ} (hRS : 0 < R_S) :
    R_S / (R_S + R_S) = 1 / 2 := by
  have hRS_ne : R_S ≠ 0 := ne_of_gt hRS
  field_simp [hRS_ne]
  ring

/-- Active power delivered to a complex load impedance `Z_L` from an AC source with
phasor voltage `V` and internal impedance `Z_S`. -/
public noncomputable def acPower (V Z_S Z_L : ℂ) : ℝ :=
  (‖V‖ ^ 2 / 2) * Z_L.re / ‖Z_S + Z_L‖ ^ 2

private lemma norm_sq_add_eq (Z_S Z_L : ℂ) :
    ‖Z_S + Z_L‖ ^ 2 = (Z_S.re + Z_L.re) ^ 2 + (Z_S.im + Z_L.im) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im]
  ring

/-- **Maximum Power Transfer Theorem (AC inequality)** (Q17103352): for `Z_S.re > 0` and
`Z_L.re ≥ 0`, `acPower V Z_S Z_L ≤ ‖V‖^2 / (8 * Z_S.re)`. -/
public theorem maximum_power_ac_le (V : ℂ) {Z_S Z_L : ℂ}
    (hZS : 0 < Z_S.re) (hZL : 0 ≤ Z_L.re) :
    acPower V Z_S Z_L ≤ ‖V‖ ^ 2 / (8 * Z_S.re) := by
  have hre : 0 < Z_S.re + Z_L.re := by linarith
  have hnorm_pos : 0 < ‖Z_S + Z_L‖ ^ 2 := by
    rw [norm_sq_add_eq]
    positivity
  have hdiff : ‖V‖ ^ 2 / (8 * Z_S.re) - acPower V Z_S Z_L =
      ‖V‖ ^ 2 * ((Z_S.re - Z_L.re) ^ 2 + (Z_S.im + Z_L.im) ^ 2) /
        (8 * Z_S.re * ‖Z_S + Z_L‖ ^ 2) := by
    rw [acPower, norm_sq_add_eq]
    have hden : (Z_S.re + Z_L.re) ^ 2 + (Z_S.im + Z_L.im) ^ 2 ≠ 0 := by positivity
    field_simp [ne_of_gt hZS, hden]
    ring
  have hnonneg : 0 ≤ ‖V‖ ^ 2 / (8 * Z_S.re) - acPower V Z_S Z_L := by
    rw [hdiff]
    positivity
  linarith

/-- **Maximum Power Transfer Theorem (AC conjugate matching)** (Q17103352): for `V ≠ 0`,
`Z_S.re > 0`, and `Z_L.re ≥ 0`, `acPower V Z_S Z_L = ‖V‖^2 / (8 * Z_S.re)` if and only if
`Z_L = star Z_S`. -/
public theorem maximum_power_ac_eq_iff {V Z_S Z_L : ℂ} (hV : V ≠ 0)
    (hZS : 0 < Z_S.re) (hZL : 0 ≤ Z_L.re) :
    acPower V Z_S Z_L = ‖V‖ ^ 2 / (8 * Z_S.re) ↔ Z_L = star Z_S := by
  have hre : 0 < Z_S.re + Z_L.re := by linarith
  have hnorm_pos : 0 < ‖Z_S + Z_L‖ ^ 2 := by
    rw [norm_sq_add_eq]
    positivity
  have hdiff : ‖V‖ ^ 2 / (8 * Z_S.re) - acPower V Z_S Z_L =
      ‖V‖ ^ 2 * ((Z_S.re - Z_L.re) ^ 2 + (Z_S.im + Z_L.im) ^ 2) /
        (8 * Z_S.re * ‖Z_S + Z_L‖ ^ 2) := by
    rw [acPower, norm_sq_add_eq]
    have hden : (Z_S.re + Z_L.re) ^ 2 + (Z_S.im + Z_L.im) ^ 2 ≠ 0 := by positivity
    field_simp [ne_of_gt hZS, hden]
    ring
  have hden : 8 * Z_S.re * ‖Z_S + Z_L‖ ^ 2 ≠ 0 := by positivity
  constructor
  · intro heq
    have h0 : ‖V‖ ^ 2 * ((Z_S.re - Z_L.re) ^ 2 + (Z_S.im + Z_L.im) ^ 2) /
        (8 * Z_S.re * ‖Z_S + Z_L‖ ^ 2) = 0 := by
      rw [← hdiff, heq, sub_self]
    rw [div_eq_zero_iff] at h0
    rcases h0 with hnum | hden0
    · rcases mul_eq_zero.mp hnum with hV2 | hsum
      · exact absurd (norm_eq_zero.mp (sq_eq_zero_iff.mp hV2)) hV
      · have hsq1 : (Z_S.re - Z_L.re) ^ 2 = 0 := by nlinarith [sq_nonneg (Z_S.re - Z_L.re), sq_nonneg (Z_S.im + Z_L.im)]
        have hsq2 : (Z_S.im + Z_L.im) ^ 2 = 0 := by nlinarith [sq_nonneg (Z_S.re - Z_L.re), sq_nonneg (Z_S.im + Z_L.im)]
        have hre_eq : Z_L.re = Z_S.re := (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq1)).symm
        have him_eq : Z_L.im = -Z_S.im := by linarith [sq_eq_zero_iff.mp hsq2]
        apply Complex.ext
        · simpa using hre_eq
        · simpa using him_eq
    · exact absurd hden0 hden
  · rintro rfl
    have h0 : ‖V‖ ^ 2 / (8 * Z_S.re) - acPower V Z_S (star Z_S) = 0 := by
      rw [hdiff]
      simp
    linarith

end MaximumPowerTheorem
