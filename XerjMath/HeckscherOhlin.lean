/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib

/-!
# Heckscher-Ohlin Theorem

This file formalizes the **Heckscher-Ohlin theorem** (`Q1143540`) of international trade
theory for a two-country (`H`, `F`), two-good (`1`, `2`), two-factor (`K`, `L`) economy
with identical constant-returns-to-scale technology and identical homothetic preferences:

1. **Determinant / Rybczynski comparison (`endowment_output_det_identity`,
   `heckscher_ohlin_output_ratio`)**:
   for `A = [[a₁₁, a₁₂], [a₂₁, a₂₂]]` with `det A = a₁₁ a₂₂ - a₁₂ a₂₁ > 0` (good 1 is
   factor-1-intensive), `K_H * L_F - K_F * L_H = det A * (Y₁H * Y₂F - Y₁F * Y₂H)`.
   Hence if Home is relatively factor-1-abundant (`K_H / L_H > K_F / L_F`), Home's
   relative output of good 1 strictly exceeds Foreign's (`Y₁H / Y₂H > Y₁F / Y₂F`).
2. **Heckscher-Ohlin Trade Theorem (`heckscher_ohlin_theorem`)**:
   under identical homothetic preferences (`C₁H / C₂H = C₁F / C₂F`), world market
   clearing (`Y_iH + Y_iF = C_iH + C_iF`), and balanced trade (`p₁ C₁H + p₂ C₂H = p₁ Y₁H + p₂ Y₂H`),
   Home exports the factor-1-intensive good 1 (`Y₁H - C₁H > 0`) and imports good 2
   (`Y₂H - C₂H < 0`), while Foreign exports good 2 (`Y₂F - C₂F > 0`) and imports good 1
   (`Y₁F - C₁F < 0`).
-/

public section

namespace HeckscherOhlin

/-- A 2x2 constant-returns-to-scale technology matrix `A = [[a₁₁, a₁₂], [a₂₁, a₂₂]]`
where good 1 is factor-1-intensive relative to good 2 (`a₁₁ * a₂₂ - a₁₂ * a₂₁ > 0`). -/
structure Technology where
  a₁₁ : ℝ
  a₁₂ : ℝ
  a₂₁ : ℝ
  a₂₂ : ℝ
  ha₁₁ : 0 < a₁₁
  ha₁₂ : 0 < a₁₂
  ha₂₁ : 0 < a₂₁
  ha₂₂ : 0 < a₂₂
  hdet : 0 < a₁₁ * a₂₂ - a₁₂ * a₂₁

/-- Determinant of the technology matrix `A`. -/
def Technology.det (A : Technology) : ℝ :=
  A.a₁₁ * A.a₂₂ - A.a₁₂ * A.a₂₁

/-- Fundamental determinant identity linking factor endowments to outputs:
`K_H * L_F - K_F * L_H = det A * (Y₁H * Y₂F - Y₁F * Y₂H)`. -/
theorem endowment_output_det_identity (A : Technology)
    {K_H L_H K_F L_F Y₁H Y₂H Y₁F Y₂F : ℝ}
    (hKH : A.a₁₁ * Y₁H + A.a₁₂ * Y₂H = K_H)
    (hLH : A.a₂₁ * Y₁H + A.a₂₂ * Y₂H = L_H)
    (hKF : A.a₁₁ * Y₁F + A.a₁₂ * Y₂F = K_F)
    (hLF : A.a₂₁ * Y₁F + A.a₂₂ * Y₂F = L_F) :
    K_H * L_F - K_F * L_H = A.det * (Y₁H * Y₂F - Y₁F * Y₂H) := by
  rw [← hKH, ← hLH, ← hKF, ← hLF]
  dsimp [Technology.det]
  ring

/-- **Production-side Heckscher-Ohlin comparison**: if Home is relatively more abundant
in factor 1 than Foreign (`K_F / L_F < K_H / L_H`), then Home's relative output of the
factor-1-intensive good 1 strictly exceeds Foreign's (`Y₁F / Y₂F < Y₁H / Y₂H`). -/
theorem heckscher_ohlin_output_ratio (A : Technology)
    {K_H L_H K_F L_F Y₁H Y₂H Y₁F Y₂F : ℝ}
    (hLH : 0 < L_H) (hLF : 0 < L_F)
    (hY₂H : 0 < Y₂H) (hY₂F : 0 < Y₂F)
    (hKH_eq : A.a₁₁ * Y₁H + A.a₁₂ * Y₂H = K_H)
    (hLH_eq : A.a₂₁ * Y₁H + A.a₂₂ * Y₂H = L_H)
    (hKF_eq : A.a₁₁ * Y₁F + A.a₁₂ * Y₂F = K_F)
    (hLF_eq : A.a₂₁ * Y₁F + A.a₂₂ * Y₂F = L_F)
    (habund : K_F / L_F < K_H / L_H) :
    Y₁F / Y₂F < Y₁H / Y₂H := by
  have hKL : 0 < K_H * L_F - K_F * L_H := by
    rw [div_lt_div_iff₀ hLF hLH] at habund
    linarith
  have hid := endowment_output_det_identity A hKH_eq hLH_eq hKF_eq hLF_eq
  have hY : 0 < Y₁H * Y₂F - Y₁F * Y₂H := by
    have hdet_pos : 0 < A.det := A.hdet
    nlinarith
  rw [div_lt_div_iff₀ hY₂F hY₂H]
  linarith

/-- **Heckscher-Ohlin Theorem (Balanced Free-Trade Pattern)**:
given two countries `H` and `F` sharing technology `A` with full employment, positive
outputs, identical homothetic consumption ratios (`C₁H / C₂H = C₁F / C₂F`), world
market clearing, and balanced trade at positive free-trade prices `(p₁, p₂)`:
if Home is relatively abundant in factor 1 (`K_F / L_F < K_H / L_H`), then Home
exports good 1 (`0 < Y₁H - C₁H`) and imports good 2 (`Y₂H - C₂H < 0`), while Foreign
exports good 2 (`0 < Y₂F - C₂F`) and imports good 1 (`Y₁F - C₁F < 0`). -/
theorem heckscher_ohlin_theorem (A : Technology)
    {K_H L_H K_F L_F Y₁H Y₂H Y₁F Y₂F C₁H C₂H C₁F C₂F p₁ p₂ : ℝ}
    (hLH : 0 < L_H) (hLF : 0 < L_F)
    (hY₁H : 0 < Y₁H) (hY₂H : 0 < Y₂H) (hY₂F : 0 < Y₂F)
    (hC₂H : 0 < C₂H) (hC₂F : 0 < C₂F)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hKH_eq : A.a₁₁ * Y₁H + A.a₁₂ * Y₂H = K_H)
    (hLH_eq : A.a₂₁ * Y₁H + A.a₂₂ * Y₂H = L_H)
    (hKF_eq : A.a₁₁ * Y₁F + A.a₁₂ * Y₂F = K_F)
    (hLF_eq : A.a₂₁ * Y₁F + A.a₂₂ * Y₂F = L_F)
    (habund : K_F / L_F < K_H / L_H)
    (hhomo : C₁H / C₂H = C₁F / C₂F)
    (hmkt₁ : Y₁H + Y₁F = C₁H + C₁F)
    (hmkt₂ : Y₂H + Y₂F = C₂H + C₂F)
    (hbal : p₁ * C₁H + p₂ * C₂H = p₁ * Y₁H + p₂ * Y₂H) :
    0 < Y₁H - C₁H ∧ Y₂H - C₂H < 0 ∧
      Y₁F - C₁F < 0 ∧ 0 < Y₂F - C₂F := by
  have hratio := heckscher_ohlin_output_ratio A hLH hLF hY₂H hY₂F
    hKH_eq hLH_eq hKF_eq hLF_eq habund
  have hYcross : Y₁F * Y₂H < Y₁H * Y₂F := (div_lt_div_iff₀ hY₂F hY₂H).mp hratio
  have hCcross : C₁H * C₂F = C₁F * C₂H := (div_eq_div_iff hC₂H.ne' hC₂F.ne').mp hhomo
  have hworld : C₁H * (Y₂H + Y₂F) = C₂H * (Y₁H + Y₁F) := by
    calc C₁H * (Y₂H + Y₂F) = C₁H * (C₂H + C₂F) := by rw [hmkt₂]
      _ = C₁H * C₂H + C₁H * C₂F := by ring
      _ = C₁H * C₂H + C₁F * C₂H := by rw [hCcross]
      _ = C₂H * (C₁H + C₁F) := by ring
      _ = C₂H * (Y₁H + Y₁F) := by rw [hmkt₁]
  have hHC : C₁H * Y₂H < Y₁H * C₂H := by
    have hpos : 0 < Y₂H + Y₂F := add_pos hY₂H hY₂F
    have hmul : C₁H * Y₂H * (Y₂H + Y₂F) < Y₁H * C₂H * (Y₂H + Y₂F) := by
      calc C₁H * Y₂H * (Y₂H + Y₂F)
          = C₁H * (Y₂H + Y₂F) * Y₂H := by ring
        _ = C₂H * (Y₁H + Y₁F) * Y₂H := by rw [hworld]
        _ = C₂H * (Y₁H * Y₂H + Y₁F * Y₂H) := by ring
        _ < C₂H * (Y₁H * Y₂H + Y₁H * Y₂F) := by nlinarith
        _ = Y₁H * C₂H * (Y₂H + Y₂F) := by ring
    exact lt_of_mul_lt_mul_right hmul hpos.le
  have hX_ineq : Y₁H * (Y₂H - C₂H) < Y₂H * (Y₁H - C₁H) := by linarith
  have hbal' : p₁ * (Y₁H - C₁H) + p₂ * (Y₂H - C₂H) = 0 := by linarith
  have hX₁_pos : 0 < Y₁H - C₁H := by
    have hpos_val : 0 < p₁ * Y₁H + p₂ * Y₂H := add_pos (mul_pos hp₁ hY₁H) (mul_pos hp₂ hY₂H)
    have hprod : 0 < (p₁ * Y₁H + p₂ * Y₂H) * (Y₁H - C₁H) := by
      calc (p₁ * Y₁H + p₂ * Y₂H) * (Y₁H - C₁H)
          = p₂ * (Y₂H * (Y₁H - C₁H)) + Y₁H * (p₁ * (Y₁H - C₁H)) := by ring
        _ = p₂ * (Y₂H * (Y₁H - C₁H)) + Y₁H * (-p₂ * (Y₂H - C₂H)) := by
            have : p₁ * (Y₁H - C₁H) = -p₂ * (Y₂H - C₂H) := by linarith
            rw [this]
        _ = p₂ * (Y₂H * (Y₁H - C₁H) - Y₁H * (Y₂H - C₂H)) := by ring
        _ > 0 := mul_pos hp₂ (sub_pos.mpr hX_ineq)
    exact pos_of_mul_pos_right hprod hpos_val.le
  have hX₂_neg : Y₂H - C₂H < 0 := by nlinarith
  refine ⟨hX₁_pos, hX₂_neg, ?_, ?_⟩
  · linarith
  · linarith

end HeckscherOhlin

end
