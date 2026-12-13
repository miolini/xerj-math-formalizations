/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib

/-!
# Stolper-Samuelson Theorem

This file formalizes the **Stolper-Samuelson theorem** (`Q977912`) of international trade
theory in both Jones's cost-share hat-algebra form and exact finite-change comparative-statics
form for a 2-good, 2-factor competitive economy:

1. **Cost-share magnification (`CostShareMatrix`, `stolper_samuelson_magnification`)**:
   for a 2x2 positive cost-share matrix `Θ` with row sums 1 and `det Θ = θ₁₁ θ₂₂ - θ₁₂ θ₂₁ > 0`
   (good 1 is factor-1-intensive), the zero-profit hat equations
   `p̂₁ = θ₁₁ ŵ₁ + θ₁₂ ŵ₂`, `p̂₂ = θ₂₁ ŵ₁ + θ₂₂ ŵ₂` imply the magnification identities
   `ŵ₁ - p̂₁ = (θ₁₂ / det Θ) * (p̂₁ - p̂₂)` and `p̂₂ - ŵ₂ = (θ₂₁ / det Θ) * (p̂₁ - p̂₂)`,
   so `p̂₁ > p̂₂` yields `ŵ₁ > p̂₁ > p̂₂ > ŵ₂`.
2. **Exact 2x2 zero-profit economy (`TwoByTwoEconomy`, `stolper_samuelson_exact`,
   `stolper_samuelson_real_returns`)**:
   given positive unit input matrix `A = [[a₁₁, a₁₂], [a₂₁, a₂₂]]` with `a₁₁ a₂₂ - a₁₂ a₂₁ > 0`
   and zero-profit equilibria `(p, w)` and `(p', w')`, a relative price increase
   `p₁' / p₁ > p₂' / p₂` implies `w₁' / w₁ > p₁' / p₁ > p₂' / p₂ > w₂' / w₂`.
   When `p₁' > p₁` and `p₂' = p₂`, factor 1's real return strictly rises in terms of both goods
   while factor 2's real return strictly falls in terms of both goods.
-/

public section

namespace StolperSamuelson

/-! ### 1. Cost-Share Matrix and Jones Magnification Effect -/

/-- A 2x2 positive cost-share matrix `Θ = [[θ₁₁, θ₁₂], [θ₂₁, θ₂₂]]` where good 1 is
factor-1-intensive (`det Θ = θ₁₁ θ₂₂ - θ₁₂ θ₂₁ > 0`). -/
structure CostShareMatrix where
  θ₁₁ : ℝ
  θ₁₂ : ℝ
  θ₂₁ : ℝ
  θ₂₂ : ℝ
  hθ₁₁ : 0 < θ₁₁
  hθ₁₂ : 0 < θ₁₂
  hθ₂₁ : 0 < θ₂₁
  hθ₂₂ : 0 < θ₂₂
  row1 : θ₁₁ + θ₁₂ = 1
  row2 : θ₂₁ + θ₂₂ = 1
  hdet : 0 < θ₁₁ * θ₂₂ - θ₁₂ * θ₂₁

/-- Determinant of a `CostShareMatrix`. -/
def CostShareMatrix.det (Θ : CostShareMatrix) : ℝ :=
  Θ.θ₁₁ * Θ.θ₂₂ - Θ.θ₁₂ * Θ.θ₂₁

/-- Since row sums are 1, `det Θ = θ₁₁ - θ₂₁ = θ₂₂ - θ₁₂`. -/
theorem CostShareMatrix.det_eq_sub (Θ : CostShareMatrix) :
    Θ.det = Θ.θ₁₁ - Θ.θ₂₁ ∧ Θ.det = Θ.θ₂₂ - Θ.θ₁₂ := by
  have h1 := Θ.row1
  have h2 := Θ.row2
  constructor <;> dsimp [CostShareMatrix.det]
  · linear_combination Θ.θ₁₁ * h2 - Θ.θ₂₁ * h1
  · linear_combination Θ.θ₂₂ * h1 - Θ.θ₁₂ * h2

/-- **Magnification identities** in hat-algebra:
`ŵ₁ - p̂₁ = (θ₁₂ / det Θ) * (p̂₁ - p̂₂)` and `p̂₂ - ŵ₂ = (θ₂₁ / det Θ) * (p̂₁ - p̂₂)`. -/
theorem magnification_identities (Θ : CostShareMatrix)
    (pHat₁ pHat₂ wHat₁ wHat₂ : ℝ)
    (hp₁ : pHat₁ = Θ.θ₁₁ * wHat₁ + Θ.θ₁₂ * wHat₂)
    (hp₂ : pHat₂ = Θ.θ₂₁ * wHat₁ + Θ.θ₂₂ * wHat₂) :
    wHat₁ - pHat₁ = (Θ.θ₁₂ / Θ.det) * (pHat₁ - pHat₂) ∧
      pHat₂ - wHat₂ = (Θ.θ₂₁ / Θ.det) * (pHat₁ - pHat₂) := by
  have hdet_ne : Θ.det ≠ 0 := Θ.hdet.ne'
  obtain ⟨hd1, _⟩ := Θ.det_eq_sub
  have h12 : Θ.θ₁₂ = 1 - Θ.θ₁₁ := by linarith [Θ.row1]
  have h22 : Θ.θ₂₂ = 1 - Θ.θ₂₁ := by linarith [Θ.row2]
  have hdiff1 : Θ.det * (wHat₁ - pHat₁) = Θ.θ₁₂ * (pHat₁ - pHat₂) := by
    rw [hd1, hp₁, hp₂, h12, h22]
    ring
  have hdiff2 : Θ.det * (pHat₂ - wHat₂) = Θ.θ₂₁ * (pHat₁ - pHat₂) := by
    rw [hd1, hp₁, hp₂, h12, h22]
    ring
  constructor
  · field_simp
    linarith
  · field_simp
    linarith

/-- **Stolper-Samuelson Theorem (Magnification Effect)**: if `p̂₁ > p̂₂`, then
`ŵ₁ > p̂₁ > p̂₂ > ŵ₂`. -/
theorem stolper_samuelson_magnification (Θ : CostShareMatrix)
    (pHat₁ pHat₂ wHat₁ wHat₂ : ℝ)
    (hp₁ : pHat₁ = Θ.θ₁₁ * wHat₁ + Θ.θ₁₂ * wHat₂)
    (hp₂ : pHat₂ = Θ.θ₂₁ * wHat₁ + Θ.θ₂₂ * wHat₂)
    (hinc : pHat₂ < pHat₁) :
    pHat₁ < wHat₁ ∧ wHat₂ < pHat₂ := by
  obtain ⟨h1, h2⟩ := magnification_identities Θ pHat₁ pHat₂ wHat₁ wHat₂ hp₁ hp₂
  have hpos1 : 0 < (Θ.θ₁₂ / Θ.det) * (pHat₁ - pHat₂) :=
    mul_pos (div_pos Θ.hθ₁₂ Θ.hdet) (sub_pos.mpr hinc)
  have hpos2 : 0 < (Θ.θ₂₁ / Θ.det) * (pHat₁ - pHat₂) :=
    mul_pos (div_pos Θ.hθ₂₁ Θ.hdet) (sub_pos.mpr hinc)
  constructor <;> linarith

/-- **Real-return corollary (hat-algebra)**: if `p̂₁ > 0` and `p̂₂ = 0`, then factor 1's
return rises more than `p̂₁` (`ŵ₁ > p̂₁ > 0`) while factor 2's return falls (`ŵ₂ < 0`). -/
theorem stolper_samuelson_magnification_zero (Θ : CostShareMatrix)
    (pHat₁ wHat₁ wHat₂ : ℝ)
    (hp₁ : pHat₁ = Θ.θ₁₁ * wHat₁ + Θ.θ₁₂ * wHat₂)
    (hp₂ : 0 = Θ.θ₂₁ * wHat₁ + Θ.θ₂₂ * wHat₂)
    (hinc : 0 < pHat₁) :
    pHat₁ < wHat₁ ∧ wHat₂ < 0 :=
  stolper_samuelson_magnification Θ pHat₁ 0 wHat₁ wHat₂ hp₁ hp₂ hinc

/-! ### 2. Exact 2x2 Competitive Economy Form -/

/-- A 2-good, 2-factor competitive economy with positive unit input matrix
`A = [[a₁₁, a₁₂], [a₂₁, a₂₂]]` where good 1 is factor-1-intensive (`a₁₁ a₂₂ - a₁₂ a₂₁ > 0`). -/
structure TwoByTwoEconomy where
  a₁₁ : ℝ
  a₁₂ : ℝ
  a₂₁ : ℝ
  a₂₂ : ℝ
  ha₁₁ : 0 < a₁₁
  ha₁₂ : 0 < a₁₂
  ha₂₁ : 0 < a₂₁
  ha₂₂ : 0 < a₂₂
  hdet : 0 < a₁₁ * a₂₂ - a₁₂ * a₂₁

/-- The induced cost-share matrix at positive factor prices `(w₁, w₂)`. -/
noncomputable def TwoByTwoEconomy.costShare (E : TwoByTwoEconomy) (w₁ w₂ : ℝ)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) : CostShareMatrix where
  θ₁₁ := E.a₁₁ * w₁ / (E.a₁₁ * w₁ + E.a₂₁ * w₂)
  θ₁₂ := E.a₂₁ * w₂ / (E.a₁₁ * w₁ + E.a₂₁ * w₂)
  θ₂₁ := E.a₁₂ * w₁ / (E.a₁₂ * w₁ + E.a₂₂ * w₂)
  θ₂₂ := E.a₂₂ * w₂ / (E.a₁₂ * w₁ + E.a₂₂ * w₂)
  hθ₁₁ := div_pos (mul_pos E.ha₁₁ hw₁) (add_pos (mul_pos E.ha₁₁ hw₁) (mul_pos E.ha₂₁ hw₂))
  hθ₁₂ := div_pos (mul_pos E.ha₂₁ hw₂) (add_pos (mul_pos E.ha₁₁ hw₁) (mul_pos E.ha₂₁ hw₂))
  hθ₂₁ := div_pos (mul_pos E.ha₁₂ hw₁) (add_pos (mul_pos E.ha₁₂ hw₁) (mul_pos E.ha₂₂ hw₂))
  hθ₂₂ := div_pos (mul_pos E.ha₂₂ hw₂) (add_pos (mul_pos E.ha₁₂ hw₁) (mul_pos E.ha₂₂ hw₂))
  row1 := by
    have hden : E.a₁₁ * w₁ + E.a₂₁ * w₂ ≠ 0 :=
      (add_pos (mul_pos E.ha₁₁ hw₁) (mul_pos E.ha₂₁ hw₂)).ne'
    field_simp
  row2 := by
    have hden : E.a₁₂ * w₁ + E.a₂₂ * w₂ ≠ 0 :=
      (add_pos (mul_pos E.ha₁₂ hw₁) (mul_pos E.ha₂₂ hw₂)).ne'
    field_simp
  hdet := by
    have hp₁ : 0 < E.a₁₁ * w₁ + E.a₂₁ * w₂ := add_pos (mul_pos E.ha₁₁ hw₁) (mul_pos E.ha₂₁ hw₂)
    have hp₂ : 0 < E.a₁₂ * w₁ + E.a₂₂ * w₂ := add_pos (mul_pos E.ha₁₂ hw₁) (mul_pos E.ha₂₂ hw₂)
    have h1 : E.a₁₁ * w₁ / (E.a₁₁ * w₁ + E.a₂₁ * w₂) *
          (E.a₂₂ * w₂ / (E.a₁₂ * w₁ + E.a₂₂ * w₂)) -
        E.a₂₁ * w₂ / (E.a₁₁ * w₁ + E.a₂₁ * w₂) *
          (E.a₁₂ * w₁ / (E.a₁₂ * w₁ + E.a₂₂ * w₂)) =
        (w₁ * w₂ * (E.a₁₁ * E.a₂₂ - E.a₁₂ * E.a₂₁)) /
          ((E.a₁₁ * w₁ + E.a₂₁ * w₂) * (E.a₁₂ * w₁ + E.a₂₂ * w₂)) := by
      field_simp
    rw [h1]
    exact div_pos (mul_pos (mul_pos hw₁ hw₂) E.hdet) (mul_pos hp₁ hp₂)

/-- **Exact Stolper-Samuelson Theorem**: in a 2x2 competitive economy with zero-profit
pricing `(p₁, p₂) = Aᵀ w` and `(p₁', p₂') = Aᵀ w'`, a relative increase in the price
of good 1 (`p₁' / p₁ > p₂' / p₂`) causes the magnification chain:
`w₁' / w₁ > p₁' / p₁ > p₂' / p₂ > w₂' / w₂`. -/
theorem stolper_samuelson_exact (E : TwoByTwoEconomy)
    {p₁ p₂ p₁' p₂' w₁ w₂ w₁' w₂' : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hz₁ : p₁ = E.a₁₁ * w₁ + E.a₂₁ * w₂)
    (hz₂ : p₂ = E.a₁₂ * w₁ + E.a₂₂ * w₂)
    (hz₁' : p₁' = E.a₁₁ * w₁' + E.a₂₁ * w₂')
    (hz₂' : p₂' = E.a₁₂ * w₁' + E.a₂₂ * w₂')
    (hrel : p₂' / p₂ < p₁' / p₁) :
    p₁' / p₁ < w₁' / w₁ ∧ w₂' / w₂ < p₂' / p₂ := by
  have hp₁ : 0 < p₁ := by rw [hz₁]; exact add_pos (mul_pos E.ha₁₁ hw₁) (mul_pos E.ha₂₁ hw₂)
  have hp₂ : 0 < p₂ := by rw [hz₂]; exact add_pos (mul_pos E.ha₁₂ hw₁) (mul_pos E.ha₂₂ hw₂)
  let Θ := E.costShare w₁ w₂ hw₁ hw₂
  let pHat₁ := (p₁' - p₁) / p₁
  let pHat₂ := (p₂' - p₂) / p₂
  let wHat₁ := (w₁' - w₁) / w₁
  let wHat₂ := (w₂' - w₂) / w₂
  have hhp₁ : pHat₁ = Θ.θ₁₁ * wHat₁ + Θ.θ₁₂ * wHat₂ := by
    dsimp [pHat₁, wHat₁, wHat₂, Θ, TwoByTwoEconomy.costShare]
    rw [← hz₁]
    field_simp
    linarith
  have hhp₂ : pHat₂ = Θ.θ₂₁ * wHat₁ + Θ.θ₂₂ * wHat₂ := by
    dsimp [pHat₂, wHat₁, wHat₂, Θ, TwoByTwoEconomy.costShare]
    rw [← hz₂]
    field_simp
    linarith
  have hinc : pHat₂ < pHat₁ := by
    dsimp [pHat₁, pHat₂]
    have h1 : (p₁' - p₁) / p₁ = p₁' / p₁ - 1 := by field_simp
    have h2 : (p₂' - p₂) / p₂ = p₂' / p₂ - 1 := by field_simp
    linarith
  obtain ⟨hm1, hm2⟩ := stolper_samuelson_magnification Θ pHat₁ pHat₂ wHat₁ wHat₂ hhp₁ hhp₂ hinc
  have hw1_eq : wHat₁ = w₁' / w₁ - 1 := by dsimp [wHat₁]; field_simp
  have hw2_eq : wHat₂ = w₂' / w₂ - 1 := by dsimp [wHat₂]; field_simp
  have hp1_eq : pHat₁ = p₁' / p₁ - 1 := by dsimp [pHat₁]; field_simp
  have hp2_eq : pHat₂ = p₂' / p₂ - 1 := by dsimp [pHat₂]; field_simp
  constructor <;> linarith

/-- **Real-return Stolper-Samuelson Corollary**: when `p₁' > p₁` and `p₂' = p₂`,
factor 1's real return strictly increases in terms of both goods (`w₁' / p₁' > w₁ / p₁`
and `w₁' / p₂' > w₁ / p₂`), while factor 2's real return strictly decreases in terms
of both goods (`w₂' / p₁' < w₂ / p₁` and `w₂' / p₂' < w₂ / p₂`). -/
theorem stolper_samuelson_real_returns (E : TwoByTwoEconomy)
    {p₁ p₂ p₁' w₁ w₂ w₁' w₂' : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hz₁ : p₁ = E.a₁₁ * w₁ + E.a₂₁ * w₂)
    (hz₂ : p₂ = E.a₁₂ * w₁ + E.a₂₂ * w₂)
    (hz₁' : p₁' = E.a₁₁ * w₁' + E.a₂₁ * w₂')
    (hz₂' : p₂ = E.a₁₂ * w₁' + E.a₂₂ * w₂')
    (hp_inc : p₁ < p₁') :
    w₁ / p₁ < w₁' / p₁' ∧ w₁ / p₂ < w₁' / p₂ ∧
      w₂' / p₁' < w₂ / p₁ ∧ w₂' / p₂ < w₂ / p₂ := by
  have hp₁ : 0 < p₁ := by rw [hz₁]; exact add_pos (mul_pos E.ha₁₁ hw₁) (mul_pos E.ha₂₁ hw₂)
  have hp₂ : 0 < p₂ := by rw [hz₂]; exact add_pos (mul_pos E.ha₁₂ hw₁) (mul_pos E.ha₂₂ hw₂)
  have hp₁' : 0 < p₁' := lt_trans hp₁ hp_inc
  have hrel : p₂ / p₂ < p₁' / p₁ := by
    rw [div_self hp₂.ne', one_lt_div hp₁]
    exact hp_inc
  obtain ⟨h1, h2⟩ := stolper_samuelson_exact E hw₁ hw₂ hz₁ hz₂ hz₁' hz₂' hrel
  rw [div_self hp₂.ne'] at h2
  have h1_gt_1 : 1 < p₁' / p₁ := (one_lt_div hp₁).mpr hp_inc
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hp₁ hp₁']
    have hmul : p₁' / p₁ * w₁ < w₁' := (lt_div_iff₀ hw₁).mp h1
    rw [div_mul_eq_mul_div, div_lt_iff₀ hp₁] at hmul
    linarith
  · rw [div_lt_div_iff₀ hp₂ hp₂]
    have hw1_lt : w₁ < w₁' := (one_lt_div hw₁).mp (lt_trans h1_gt_1 h1)
    nlinarith
  · rw [div_lt_div_iff₀ hp₁' hp₁]
    have hw2_lt : w₂' < w₂ := (div_lt_one hw₂).mp h2
    nlinarith
  · rw [div_lt_div_iff₀ hp₂ hp₂]
    have hw2_lt : w₂' < w₂ := (div_lt_one hw₂).mp h2
    nlinarith

end StolperSamuelson

end
