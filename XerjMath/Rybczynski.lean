module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Rybczynski Theorem

This file formalizes the **Rybczynski theorem** (`Q1348736`) in international trade and
2-good, 2-factor general equilibrium theory:

1. **Pure factor-expansion Rybczynski theorem (`rybczynski_theorem`)**:
   In a 2-good, 2-factor full-employment economy `A *ᵥ Y = V` with positive unit input
   coefficients `a₁₁, a₁₂, a₂₁, a₂₂ > 0` and factor-intensity condition
   `det A = a₁₁ * a₂₂ - a₁₂ * a₂₁ > 0`, an increase in factor-1 endowment (`ΔV₁ > 0`,
   `ΔV₂ = 0`) at constant goods prices causes a strictly larger proportional increase in
   output of the factor-1-intensive good (`ΔY₁ / Y₁ > ΔV₁ / V₁ > 0`) and an absolute
   decrease in output of the other good (`ΔY₂ < 0`).
2. **General magnification effect (`rybczynski_magnification`)**:
   Whenever `ΔV₁ / V₁ > ΔV₂ / V₂`, the proportional output changes satisfy the full
   magnification chain `ΔY₁ / Y₁ > ΔV₁ / V₁ > ΔV₂ / V₂ > ΔY₂ / Y₂`.
3. **Matrix form (`rybczynski_matrix`)**:
   Formulation using `Matrix (Fin 2) (Fin 2) ℝ` and `Matrix.mulVec`.
-/

@[expose] public section

namespace Rybczynski

/-- A 2-good, 2-factor Leontief / Heckscher-Ohlin technology matrix
`[[a₁₁, a₁₂], [a₂₁, a₂₂]]` with strictly positive entries and `det A > 0`
(good 1 is factor-1-intensive relative to good 2). -/
structure Tech2x2 where
  a₁₁ : ℝ
  a₁₂ : ℝ
  a₂₁ : ℝ
  a₂₂ : ℝ
  ha₁₁ : 0 < a₁₁
  ha₁₂ : 0 < a₁₂
  ha₂₁ : 0 < a₂₁
  ha₂₂ : 0 < a₂₂
  hdet : 0 < a₁₁ * a₂₂ - a₁₂ * a₂₁

/-- Determinant `a₁₁ * a₂₂ - a₁₂ * a₂₁` of the 2x2 technology matrix. -/
def Tech2x2.det (A : Tech2x2) : ℝ := A.a₁₁ * A.a₂₂ - A.a₁₂ * A.a₂₁

/-- Full-employment condition `A * Y = V` for outputs `(Y₁, Y₂)` and factor endowments `(V₁, V₂)`. -/
def Tech2x2.FullEmployment (A : Tech2x2) (Y₁ Y₂ V₁ V₂ : ℝ) : Prop :=
  A.a₁₁ * Y₁ + A.a₁₂ * Y₂ = V₁ ∧ A.a₂₁ * Y₁ + A.a₂₂ * Y₂ = V₂

/-- Cramer's rule solution for output changes `(ΔY₁, ΔY₂)` in terms of endowment changes
`(ΔV₁, ΔV₂)` at constant goods prices. -/
lemma Tech2x2.cramer_diff (A : Tech2x2) {ΔY₁ ΔY₂ ΔV₁ ΔV₂ : ℝ}
    (h1 : A.a₁₁ * ΔY₁ + A.a₁₂ * ΔY₂ = ΔV₁)
    (h2 : A.a₂₁ * ΔY₁ + A.a₂₂ * ΔY₂ = ΔV₂) :
    ΔY₁ = (A.a₂₂ * ΔV₁ - A.a₁₂ * ΔV₂) / A.det ∧
      ΔY₂ = (A.a₁₁ * ΔV₂ - A.a₂₁ * ΔV₁) / A.det := by
  have hdet_ne : A.det ≠ 0 := A.hdet.ne'
  constructor
  · field_simp [hdet_ne]
    rw [← h1, ← h2, Tech2x2.det]
    ring
  · field_simp [hdet_ne]
    rw [← h1, ← h2, Tech2x2.det]
    ring

/-- **Rybczynski Theorem (Pure Factor-1 Expansion)** (`Q1348736`):
If `(Y₁, Y₂)` (`Y₁ > 0`, `Y₂ > 0`) satisfies full employment for `(V₁, V₂)` and endowments
change by `(ΔV₁, 0)` with `ΔV₁ > 0`, then at constant goods prices:
1. `ΔY₁ > 0` and `ΔY₂ < 0` (output of good 1 rises, output of good 2 falls).
2. `ΔY₁ / Y₁ > ΔV₁ / V₁ > 0` (magnification effect). -/
theorem rybczynski_theorem (A : Tech2x2) {Y₁ Y₂ V₁ V₂ ΔY₁ ΔY₂ ΔV₁ : ℝ}
    (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂)
    (hFE : A.FullEmployment Y₁ Y₂ V₁ V₂)
    (hΔV₁ : 0 < ΔV₁)
    (hΔ1 : A.a₁₁ * ΔY₁ + A.a₁₂ * ΔY₂ = ΔV₁)
    (hΔ2 : A.a₂₁ * ΔY₁ + A.a₂₂ * ΔY₂ = 0) :
    0 < ΔY₁ ∧ ΔY₂ < 0 ∧ ΔV₁ / V₁ < ΔY₁ / Y₁ ∧ 0 < ΔV₁ / V₁ := by
  obtain ⟨hc1, hc2⟩ := A.cramer_diff hΔ1 hΔ2
  have hdet_pos : 0 < A.det := A.hdet
  have hV₁_pos : 0 < V₁ := by
    have := hFE.1
    nlinarith [A.ha₁₁, A.ha₁₂]
  have hΔY₁_pos : 0 < ΔY₁ := by
    rw [hc1]
    simp only [mul_zero, sub_zero]
    exact div_pos (mul_pos A.ha₂₂ hΔV₁) hdet_pos
  have hΔY₂_neg : ΔY₂ < 0 := by
    rw [hc2]
    simp only [mul_zero, zero_sub]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos A.ha₂₁ hΔV₁)) hdet_pos
  have hmag : ΔV₁ / V₁ < ΔY₁ / Y₁ := by
    rw [hc1]
    simp only [mul_zero, sub_zero]
    rw [div_div, div_lt_div_iff₀ hV₁_pos (mul_pos hdet_pos hY₁)]
    have hV₁_eq : V₁ = A.a₁₁ * Y₁ + A.a₁₂ * Y₂ := hFE.1.symm
    rw [hV₁_eq]
    have hdiff : (A.a₂₂ * ΔV₁) * (A.a₁₁ * Y₁ + A.a₁₂ * Y₂) - ΔV₁ * (A.det * Y₁) =
        ΔV₁ * (A.a₁₂ * A.a₂₁ * Y₁ + A.a₁₂ * A.a₂₂ * Y₂) := by
      simp only [Tech2x2.det]; ring
    have hpos_diff : 0 < ΔV₁ * (A.a₁₂ * A.a₂₁ * Y₁ + A.a₁₂ * A.a₂₂ * Y₂) := by
      refine mul_pos hΔV₁ (add_pos ?_ ?_)
      · exact mul_pos (mul_pos A.ha₁₂ A.ha₂₁) hY₁
      · exact mul_pos (mul_pos A.ha₁₂ A.ha₂₂) hY₂
    linarith
  exact ⟨hΔY₁_pos, hΔY₂_neg, hmag, div_pos hΔV₁ hV₁_pos⟩

/-- **General Rybczynski Magnification Effect**:
For positive outputs `Y₁, Y₂ > 0` and endowments `V₁, V₂ > 0` under full employment,
if `ΔV₁ / V₁ > ΔV₂ / V₂`, then:
`ΔY₁ / Y₁ > ΔV₁ / V₁ > ΔV₂ / V₂ > ΔY₂ / Y₂`. -/
theorem rybczynski_magnification (A : Tech2x2) {Y₁ Y₂ V₁ V₂ ΔY₁ ΔY₂ ΔV₁ ΔV₂ : ℝ}
    (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂)
    (hFE : A.FullEmployment Y₁ Y₂ V₁ V₂)
    (hΔ1 : A.a₁₁ * ΔY₁ + A.a₁₂ * ΔY₂ = ΔV₁)
    (hΔ2 : A.a₂₁ * ΔY₁ + A.a₂₂ * ΔY₂ = ΔV₂)
    (hrel : ΔV₂ / V₂ < ΔV₁ / V₁) :
    ΔY₂ / Y₂ < ΔV₂ / V₂ ∧ ΔV₂ / V₂ < ΔV₁ / V₁ ∧ ΔV₁ / V₁ < ΔY₁ / Y₁ := by
  have hV₁_pos : 0 < V₁ := by nlinarith [hFE.1, A.ha₁₁, A.ha₁₂]
  have hV₂_pos : 0 < V₂ := by nlinarith [hFE.2, A.ha₂₁, A.ha₂₂]
  let s₁₁ := A.a₁₁ * Y₁ / V₁
  let s₁₂ := A.a₁₂ * Y₂ / V₁
  let s₂₁ := A.a₂₁ * Y₁ / V₂
  let s₂₂ := A.a₂₂ * Y₂ / V₂
  have hs₁₁ : 0 < s₁₁ := div_pos (mul_pos A.ha₁₁ hY₁) hV₁_pos
  have hs₁₂ : 0 < s₁₂ := div_pos (mul_pos A.ha₁₂ hY₂) hV₁_pos
  have hs₂₁ : 0 < s₂₁ := div_pos (mul_pos A.ha₂₁ hY₁) hV₂_pos
  have hs₂₂ : 0 < s₂₂ := div_pos (mul_pos A.ha₂₂ hY₂) hV₂_pos
  have hsum1 : s₁₁ + s₁₂ = 1 := by
    dsimp [s₁₁, s₁₂]
    rw [← add_div, hFE.1, div_self hV₁_pos.ne']
  have hsum2 : s₂₁ + s₂₂ = 1 := by
    dsimp [s₂₁, s₂₂]
    rw [← add_div, hFE.2, div_self hV₂_pos.ne']
  have hv1_eq : ΔV₁ / V₁ = s₁₁ * (ΔY₁ / Y₁) + s₁₂ * (ΔY₂ / Y₂) := by
    dsimp [s₁₁, s₁₂]
    field_simp [hV₁_pos.ne', hY₁.ne', hY₂.ne']
    linarith [hΔ1]
  have hv2_eq : ΔV₂ / V₂ = s₂₁ * (ΔY₁ / Y₁) + s₂₂ * (ΔY₂ / Y₂) := by
    dsimp [s₂₁, s₂₂]
    field_simp [hV₂_pos.ne', hY₁.ne', hY₂.ne']
    linarith [hΔ2]
  have hs_diff : 0 < s₁₁ - s₂₁ := by
    dsimp [s₁₁, s₂₁]
    rw [div_sub_div _ _ hV₁_pos.ne' hV₂_pos.ne']
    refine div_pos ?_ (mul_pos hV₁_pos hV₂_pos)
    have hmul : A.a₁₁ * Y₁ * V₂ - V₁ * (A.a₂₁ * Y₁) = Y₁ * Y₂ * A.det := by
      rw [← hFE.1, ← hFE.2]
      simp only [Tech2x2.det]; ring
    rw [hmul]
    exact mul_pos (mul_pos hY₁ hY₂) A.hdet
  have hdiff_eq : ΔV₁ / V₁ - ΔV₂ / V₂ = (s₁₁ - s₂₁) * (ΔY₁ / Y₁ - ΔY₂ / Y₂) := by
    rw [hv1_eq, hv2_eq]
    have h12 : s₁₂ = 1 - s₁₁ := by linarith
    have h22 : s₂₂ = 1 - s₂₁ := by linarith
    rw [h12, h22]
    ring
  have hy_lt : ΔY₂ / Y₂ < ΔY₁ / Y₁ := by
    have hpos : 0 < (s₁₁ - s₂₁) * (ΔY₁ / Y₁ - ΔY₂ / Y₂) := by
      rw [← hdiff_eq]; linarith
    have hpos2 : 0 < ΔY₁ / Y₁ - ΔY₂ / Y₂ :=
      (mul_pos_iff_of_pos_left hs_diff).mp hpos
    linarith
  have hupper : ΔV₁ / V₁ < ΔY₁ / Y₁ := by
    rw [hv1_eq]
    have hmul : 0 < s₁₂ * (ΔY₁ / Y₁ - ΔY₂ / Y₂) := mul_pos hs₁₂ (sub_pos.mpr hy_lt)
    have hrew : s₁₁ * (ΔY₁ / Y₁) + s₁₂ * (ΔY₂ / Y₂) =
        ΔY₁ / Y₁ - s₁₂ * (ΔY₁ / Y₁ - ΔY₂ / Y₂) := by
      have h11 : s₁₁ = 1 - s₁₂ := by linarith
      rw [h11]; ring
    linarith
  have hlower : ΔY₂ / Y₂ < ΔV₂ / V₂ := by
    rw [hv2_eq]
    have hmul : 0 < s₂₁ * (ΔY₁ / Y₁ - ΔY₂ / Y₂) := mul_pos hs₂₁ (sub_pos.mpr hy_lt)
    have hrew : s₂₁ * (ΔY₁ / Y₁) + s₂₂ * (ΔY₂ / Y₂) =
        ΔY₂ / Y₂ + s₂₁ * (ΔY₁ / Y₁ - ΔY₂ / Y₂) := by
      have h22 : s₂₂ = 1 - s₂₁ := by linarith
      rw [h22]; ring
    linarith
  exact ⟨hlower, hrel, hupper⟩

/-- **Matrix formulation of the Rybczynski Theorem**:
For `A : Matrix (Fin 2) (Fin 2) ℝ` with positive entries and `0 < A.det`, if `A *ᵥ Y = V`
(`Y 0 > 0, Y 1 > 0`) and `A *ᵥ ΔY = ![ΔV₁, 0]` with `0 < ΔV₁`, then
`0 < ΔY 0`, `ΔY 1 < 0`, and `ΔV₁ / V 0 < ΔY 0 / Y 0`. -/
theorem rybczynski_matrix (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hpos : ∀ i j, 0 < A i j) (hdet : 0 < A.det)
    {Y V ΔY : Fin 2 → ℝ} {ΔV₁ : ℝ}
    (hY0 : 0 < Y 0) (hY1 : 0 < Y 1)
    (hFE : A.mulVec Y = V)
    (hΔV₁ : 0 < ΔV₁)
    (hΔ : A.mulVec ΔY = ![ΔV₁, 0]) :
    0 < ΔY 0 ∧ ΔY 1 < 0 ∧ ΔV₁ / V 0 < ΔY 0 / Y 0 := by
  have hdet' : 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    simpa [Matrix.det_fin_two] using hdet
  let T : Tech2x2 :=
    { a₁₁ := A 0 0
      a₁₂ := A 0 1
      a₂₁ := A 1 0
      a₂₂ := A 1 1
      ha₁₁ := hpos 0 0
      ha₁₂ := hpos 0 1
      ha₂₁ := hpos 1 0
      ha₂₂ := hpos 1 1
      hdet := hdet' }
  have hFE' : T.FullEmployment (Y 0) (Y 1) (V 0) (V 1) := by
    have h0 := congrFun hFE 0
    have h1 := congrFun hFE 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    exact ⟨h0, h1⟩
  have hΔ1 : T.a₁₁ * ΔY 0 + T.a₁₂ * ΔY 1 = ΔV₁ := by
    have h0 := congrFun hΔ 0
    simpa [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  have hΔ2 : T.a₂₁ * ΔY 0 + T.a₂₂ * ΔY 1 = 0 := by
    have h1 := congrFun hΔ 1
    simpa [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  obtain ⟨h1, h2, h3, _⟩ := rybczynski_theorem T hY0 hY1 hFE' hΔV₁ hΔ1 hΔ2
  exact ⟨h1, h2, h3⟩

end Rybczynski

end
