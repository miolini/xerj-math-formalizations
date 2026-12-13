module

public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Lerner Symmetry Theorem

This file formalizes **Lerner's symmetry theorem** (Abba Lerner, 1936) in a two-good general
equilibrium international trade economy with an exportable good `X` and an importable good `M`.

An ad valorem import tariff at rate `τ > -1` (domestic prices `(pX*, (1 + τ) pM*)` with lump-sum
rebate of tariff revenue) and an ad valorem export tax at the same rate `τ` (domestic prices
`(pX* / (1 + τ), pM*)`, equivalently `(1 - s) pX*` with `s = τ / (1 + τ)`, and lump-sum rebate of
export tax revenue) induce:
1. the exact same domestic relative price `pM / pX`,
2. the exact same consumer budget set,
3. the exact same real equilibrium allocation `(S, D, E_X, I_M)` and balanced trade at world terms
   of trade `pX* / pM*`.
-/

@[expose] public section

namespace LernerSymmetry

/-- Two-good general equilibrium trade economy with degree-0 homogeneous supply `S` and demand `D`
satisfying Walras's law. -/
structure TradeEconomy where
  /-- Domestic production `(S_X, S_M)` as a function of domestic prices `(pX, pM)`. -/
  S : ℝ → ℝ → ℝ × ℝ
  /-- Consumer demand `(D_X, D_M)` as a function of domestic prices `(pX, pM)` and income `I`. -/
  D : ℝ → ℝ → ℝ → ℝ × ℝ
  /-- Supply is homogeneous of degree 0 in `(pX, pM)`. -/
  S_hom : ∀ {lam pX pM : ℝ}, 0 < lam → S (lam * pX) (lam * pM) = S pX pM
  /-- Demand is homogeneous of degree 0 in `(pX, pM, I)`. -/
  D_hom : ∀ {lam pX pM I : ℝ}, 0 < lam → D (lam * pX) (lam * pM) (lam * I) = D pX pM I
  /-- Walras's law: consumer expenditure exhausts income. -/
  walras : ∀ {pX pM I : ℝ}, 0 < pX → 0 < pM → pX * (D pX pM I).1 + pM * (D pX pM I).2 = I

/-- Consumer budget set at domestic prices `(pX, pM)` and income `I`. -/
def budgetSet (pX pM I : ℝ) : Set (ℝ × ℝ) :=
  { c | pX * c.1 + pM * c.2 ≤ I }

/-- General equilibrium under an ad valorem import tariff `τ > -1` at world prices
`(pX_star, pM_star)` with lump-sum rebate of tariff revenue. -/
def IsImportTariffEq (E : TradeEconomy) (pX_star pM_star τ : ℝ)
    (c y : ℝ × ℝ) (I : ℝ) : Prop :=
  0 < pX_star ∧ 0 < pM_star ∧ -1 < τ ∧
    y = E.S pX_star ((1 + τ) * pM_star) ∧
    c = E.D pX_star ((1 + τ) * pM_star) I ∧
    I = pX_star * y.1 + ((1 + τ) * pM_star) * y.2 + τ * pM_star * (c.2 - y.2)

/-- General equilibrium under an ad valorem export tax `τ > -1` (equivalently `s = τ / (1 + τ)`
on export value) at world prices `(pX_star, pM_star)` with lump-sum rebate of export tax
revenue. -/
def IsExportTaxEq (E : TradeEconomy) (pX_star pM_star τ : ℝ)
    (c y : ℝ × ℝ) (I : ℝ) : Prop :=
  0 < pX_star ∧ 0 < pM_star ∧ -1 < τ ∧
    y = E.S (pX_star / (1 + τ)) pM_star ∧
    c = E.D (pX_star / (1 + τ)) pM_star I ∧
    I = (pX_star / (1 + τ)) * y.1 + pM_star * y.2 + (τ / (1 + τ)) * pX_star * (y.1 - c.1)

/-- The ad valorem export tax rate `s = τ / (1 + τ)` on export value gives domestic exportable
price `(1 - s) * pX* = pX* / (1 + τ)`. -/
theorem exportTax_price_eq {pX_star τ : ℝ} (hτ : -1 < τ) :
    (1 - τ / (1 + τ)) * pX_star = pX_star / (1 + τ) := by
  have h1τ : 1 + τ ≠ 0 := by linarith
  field_simp [h1τ]
  ring

/-- The domestic relative price `pM / pX` is identical under an import tariff `τ` and an export
tax `τ`. -/
theorem relative_price_eq {pX_star pM_star τ : ℝ} (hpX : pX_star ≠ 0) (hτ : -1 < τ) :
    ((1 + τ) * pM_star) / pX_star = pM_star / (pX_star / (1 + τ)) := by
  have h1τ : 1 + τ ≠ 0 := by linarith
  field_simp [hpX, h1τ]

/-- Rescaling `(pX, pM, I)` by `1 / (1 + τ)` leaves the consumer budget set unchanged. -/
theorem budgetSet_eq {pX_star pM_star τ I : ℝ} (hτ : -1 < τ) :
    budgetSet pX_star ((1 + τ) * pM_star) I =
      budgetSet (pX_star / (1 + τ)) pM_star (I / (1 + τ)) := by
  have h1τ_pos : 0 < 1 + τ := by linarith
  have h1τ_ne : 1 + τ ≠ 0 := ne_of_gt h1τ_pos
  ext ⟨cX, cM⟩
  simp only [budgetSet, Set.mem_ofPred_eq]
  have h_lhs : (pX_star / (1 + τ)) * cX + pM_star * cM =
      (pX_star * cX + ((1 + τ) * pM_star) * cM) / (1 + τ) := by
    field_simp [h1τ_ne]
  rw [h_lhs, div_le_div_iff_of_pos_right h1τ_pos]

/-- Balanced trade `pX* * (y.1 - c.1) = pM* * (c.2 - y.2)` holds in any import-tariff
equilibrium. -/
theorem balanced_trade_of_importTariffEq {E : TradeEconomy} {pX_star pM_star τ : ℝ}
    {c y : ℝ × ℝ} {I : ℝ} (h : IsImportTariffEq E pX_star pM_star τ c y I) :
    pX_star * (y.1 - c.1) = pM_star * (c.2 - y.2) := by
  rcases h with ⟨hpX, hpM, hτ, _, hc, hI⟩
  have h1τ_pos : 0 < 1 + τ := by linarith
  have hw := E.walras (I := I) hpX (mul_pos h1τ_pos hpM)
  rw [← hc] at hw
  linarith

/-- Balanced trade `pX* * (y.1 - c.1) = pM* * (c.2 - y.2)` holds in any export-tax
equilibrium. -/
theorem balanced_trade_of_exportTaxEq {E : TradeEconomy} {pX_star pM_star τ : ℝ}
    {c y : ℝ × ℝ} {I : ℝ} (h : IsExportTaxEq E pX_star pM_star τ c y I) :
    pX_star * (y.1 - c.1) = pM_star * (c.2 - y.2) := by
  rcases h with ⟨hpX, hpM, hτ, _, hc, hI⟩
  have h1τ_pos : 0 < 1 + τ := by linarith
  have h1τ_ne : 1 + τ ≠ 0 := ne_of_gt h1τ_pos
  have hw := E.walras (I := I) (div_pos hpX h1τ_pos) hpM
  rw [← hc] at hw
  have h_eq : (pX_star / (1 + τ)) * c.1 + pM_star * c.2 =
      (pX_star / (1 + τ)) * y.1 + pM_star * y.2 + (τ / (1 + τ)) * pX_star * (y.1 - c.1) := by
    linarith
  have h_mul := congrArg (fun t => (1 + τ) * t) h_eq
  field_simp [h1τ_ne] at h_mul
  have h_cancel : (1 + τ) * (pX_star * (y.1 - c.1)) = (1 + τ) * (pM_star * (c.2 - y.2)) := by
    have h0 := sub_eq_zero.mpr h_mul
    rw [← sub_eq_zero, ← neg_zero, ← h0]
    ring
  exact mul_left_cancel₀ h1τ_ne h_cancel

/-- **Lerner's symmetry theorem** (equivalence form):
an allocation `(c, y)` with consumer income `I` is an import-tariff equilibrium at rate `τ > -1`
if and only if the exact same real allocation `(c, y)` with rescaled consumer income `I / (1 + τ)`
is an export-tax equilibrium at rate `τ`. -/
theorem lerner_symmetry_iff (E : TradeEconomy) (pX_star pM_star τ : ℝ)
    (c y : ℝ × ℝ) (I : ℝ) :
    IsImportTariffEq E pX_star pM_star τ c y I ↔
      IsExportTaxEq E pX_star pM_star τ c y (I / (1 + τ)) := by
  constructor
  · intro h
    have hbt := balanced_trade_of_importTariffEq h
    rcases h with ⟨hpX, hpM, hτ, hy, hc, hI⟩
    have h1τ_pos : 0 < 1 + τ := by linarith
    have hinv_pos : 0 < (1 + τ)⁻¹ := inv_pos.mpr h1τ_pos
    have h1τ_ne : 1 + τ ≠ 0 := ne_of_gt h1τ_pos
    refine ⟨hpX, hpM, hτ, ?_, ?_, ?_⟩
    · have hs := E.S_hom hinv_pos (pX := pX_star) (pM := (1 + τ) * pM_star)
      have hp1 : (1 + τ)⁻¹ * pX_star = pX_star / (1 + τ) := by ring
      have hp2 : (1 + τ)⁻¹ * ((1 + τ) * pM_star) = pM_star := by field_simp [h1τ_ne]
      rw [hp1, hp2] at hs
      rw [hy, hs]
    · have hd := E.D_hom hinv_pos (pX := pX_star) (pM := (1 + τ) * pM_star) (I := I)
      have hp1 : (1 + τ)⁻¹ * pX_star = pX_star / (1 + τ) := by ring
      have hp2 : (1 + τ)⁻¹ * ((1 + τ) * pM_star) = pM_star := by field_simp [h1τ_ne]
      have hp3 : (1 + τ)⁻¹ * I = I / (1 + τ) := by ring
      rw [hp1, hp2, hp3] at hd
      rw [hc, hd]
    · have hbt' : τ * (pX_star * (y.1 - c.1)) = τ * (pM_star * (c.2 - y.2)) :=
        congrArg (τ * ·) hbt
      rw [hI]
      field_simp [h1τ_ne]
      linarith
  · intro h
    have hbt := balanced_trade_of_exportTaxEq h
    rcases h with ⟨hpX, hpM, hτ, hy, hc, hI⟩
    have h1τ_pos : 0 < 1 + τ := by linarith
    have h1τ_ne : 1 + τ ≠ 0 := ne_of_gt h1τ_pos
    refine ⟨hpX, hpM, hτ, ?_, ?_, ?_⟩
    · have hs := E.S_hom h1τ_pos (pX := pX_star / (1 + τ)) (pM := pM_star)
      have hp1 : (1 + τ) * (pX_star / (1 + τ)) = pX_star := by field_simp [h1τ_ne]
      rw [hp1] at hs
      rw [hy, hs]
    · have hd := E.D_hom h1τ_pos (pX := pX_star / (1 + τ)) (pM := pM_star) (I := I / (1 + τ))
      have hp1 : (1 + τ) * (pX_star / (1 + τ)) = pX_star := by field_simp [h1τ_ne]
      have hp3 : (1 + τ) * (I / (1 + τ)) = I := by field_simp [h1τ_ne]
      rw [hp1, hp3] at hd
      rw [hc, hd]
    · have hbt' : τ * (pX_star * (y.1 - c.1)) = τ * (pM_star * (c.2 - y.2)) :=
        congrArg (τ * ·) hbt
      have h_mul := congrArg (fun t => (1 + τ) * t) hI
      field_simp [h1τ_ne] at h_mul
      linarith

/-- **Lerner's symmetry theorem**:
given an import-tariff equilibrium `(c, y, I)` at rate `τ > -1`, the export-tax regime at rate `τ`
(with rebated income `I / (1 + τ)`) yields the exact same domestic relative price, the exact same
consumer budget set, the exact same real equilibrium `(c, y)`, and balanced trade at world terms
of trade. -/
theorem lerner_symmetry (E : TradeEconomy) (pX_star pM_star τ : ℝ)
    (c y : ℝ × ℝ) (I : ℝ) (h : IsImportTariffEq E pX_star pM_star τ c y I) :
    ((1 + τ) * pM_star) / pX_star = pM_star / (pX_star / (1 + τ)) ∧
      budgetSet pX_star ((1 + τ) * pM_star) I =
        budgetSet (pX_star / (1 + τ)) pM_star (I / (1 + τ)) ∧
      IsExportTaxEq E pX_star pM_star τ c y (I / (1 + τ)) ∧
      pX_star * (y.1 - c.1) = pM_star * (c.2 - y.2) := by
  have hpX : pX_star ≠ 0 := ne_of_gt h.1
  have hτ : -1 < τ := h.2.2.1
  exact ⟨relative_price_eq hpX hτ, budgetSet_eq hτ,
    (lerner_symmetry_iff E pX_star pM_star τ c y I).mp h,
    balanced_trade_of_importTariffEq h⟩

end LernerSymmetry
