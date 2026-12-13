/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Between

/-!
# Monge's Theorem

This file formalizes **Monge's theorem** for three circles in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`):
for any three circles with centers `O₁, O₂, O₃` and distinct positive radii `r₁, r₂, r₃`,
1. the three external homothetic centers `H₁₂, H₂₃, H₃₁` are collinear (`monges_theorem_external`),
2. any two internal homothetic centers and the third external homothetic center are collinear
   (`monges_theorem_internal_external`, and its cyclic permutations).

We also prove the basic ratio characterizations of `extCenter` and `intCenter`.
-/

namespace MongesTheorem

public section

/-- The external homothetic center of two circles with centers `O₁, O₂` and radii `r₁, r₂`:
`((r₂ - r₁)⁻¹) • (r₂ • O₁ - r₁ • O₂)`. -/
@[expose] public noncomputable def extCenter (O₁ : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ)
    (O₂ : EuclideanSpace ℝ (Fin 2)) (r₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (r₂ - r₁)⁻¹ • (r₂ • O₁ - r₁ • O₂)

/-- The internal homothetic center of two circles with centers `O₁, O₂` and radii `r₁, r₂`:
`((r₂ + r₁)⁻¹) • (r₂ • O₁ + r₁ • O₂)`. -/
@[expose] public noncomputable def intCenter (O₁ : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ)
    (O₂ : EuclideanSpace ℝ (Fin 2)) (r₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (r₂ + r₁)⁻¹ • (r₂ • O₁ + r₁ • O₂)

/-- `extCenter` is symmetric in the two circles. -/
public lemma extCenter_comm (O₁ : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ)
    (O₂ : EuclideanSpace ℝ (Fin 2)) (r₂ : ℝ) :
    extCenter O₁ r₁ O₂ r₂ = extCenter O₂ r₂ O₁ r₁ := by
  simp only [extCenter]
  rw [show r₁ - r₂ = -(r₂ - r₁) by ring, inv_neg, neg_smul, ← smul_neg, neg_sub]

/-- `intCenter` is symmetric in the two circles. -/
public lemma intCenter_comm (O₁ : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ)
    (O₂ : EuclideanSpace ℝ (Fin 2)) (r₂ : ℝ) :
    intCenter O₁ r₁ O₂ r₂ = intCenter O₂ r₂ O₁ r₁ := by
  simp only [intCenter, add_comm r₁ r₂, add_comm (r₂ • O₁) (r₁ • O₂)]

/-- The external homothetic center satisfies `r₁ • (H - O₂) = r₂ • (H - O₁)` (and hence
`dist H O₁ / r₁ = dist H O₂ / r₂`). -/
public lemma extCenter_ratio {O₁ O₂ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ} (h : r₁ ≠ r₂) :
    r₁ • (extCenter O₁ r₁ O₂ r₂ - O₂) = r₂ • (extCenter O₁ r₁ O₂ r₂ - O₁) := by
  have hne : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr h.symm
  dsimp [extCenter]
  apply smul_right_injective (EuclideanSpace ℝ (Fin 2)) hne
  calc (r₂ - r₁) • (r₁ • ((r₂ - r₁)⁻¹ • (r₂ • O₁ - r₁ • O₂) - O₂))
      = r₁ • ((r₂ - r₁) • ((r₂ - r₁)⁻¹ • (r₂ • O₁ - r₁ • O₂)) - (r₂ - r₁) • O₂) := by module
    _ = r₁ • ((r₂ • O₁ - r₁ • O₂) - (r₂ - r₁) • O₂) := by rw [smul_inv_smul₀ hne]
    _ = r₂ • ((r₂ • O₁ - r₁ • O₂) - (r₂ - r₁) • O₁) := by module
    _ = r₂ • ((r₂ - r₁) • ((r₂ - r₁)⁻¹ • (r₂ • O₁ - r₁ • O₂)) - (r₂ - r₁) • O₁) := by
          rw [smul_inv_smul₀ hne]
    _ = (r₂ - r₁) • (r₂ • ((r₂ - r₁)⁻¹ • (r₂ • O₁ - r₁ • O₂) - O₁)) := by module

/-- The internal homothetic center satisfies `r₁ • (O₂ - I) = r₂ • (I - O₁)`. -/
public lemma intCenter_ratio {O₁ O₂ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ} (h : r₂ + r₁ ≠ 0) :
    r₁ • (O₂ - intCenter O₁ r₁ O₂ r₂) = r₂ • (intCenter O₁ r₁ O₂ r₂ - O₁) := by
  dsimp [intCenter]
  apply smul_right_injective (EuclideanSpace ℝ (Fin 2)) h
  calc (r₂ + r₁) • (r₁ • (O₂ - (r₂ + r₁)⁻¹ • (r₂ • O₁ + r₁ • O₂)))
      = r₁ • ((r₂ + r₁) • O₂ - (r₂ + r₁) • ((r₂ + r₁)⁻¹ • (r₂ • O₁ + r₁ • O₂))) := by module
    _ = r₁ • ((r₂ + r₁) • O₂ - (r₂ • O₁ + r₁ • O₂)) := by rw [smul_inv_smul₀ h]
    _ = r₂ • ((r₂ • O₁ + r₁ • O₂) - (r₂ + r₁) • O₁) := by module
    _ = r₂ • ((r₂ + r₁) • ((r₂ + r₁)⁻¹ • (r₂ • O₁ + r₁ • O₂)) - (r₂ + r₁) • O₁) := by
          rw [smul_inv_smul₀ h]
    _ = (r₂ + r₁) • (r₂ • ((r₂ + r₁)⁻¹ • (r₂ • O₁ + r₁ • O₂) - O₁)) := by module

private lemma collinear_of_linear_comb {P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)} {a b c : ℝ}
    (hc : c ≠ 0) (hsum : a + b + c = 0) (hlin : a • P₁ + b • P₂ + c • P₃ = 0) :
    Collinear ℝ ({P₁, P₂, P₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨P₁, P₂ - P₁, ?_⟩
  intro p hp
  rcases hp with rfl | rfl | hp3
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨-b / c, ?_⟩
    rw [Set.mem_singleton_iff.mp hp3]
    have h1 : b • (P₂ - P₁) + c • (P₃ - P₁) = 0 := by
      calc b • (P₂ - P₁) + c • (P₃ - P₁)
          = a • P₁ + b • P₂ + c • P₃ - (a + b + c) • P₁ := by module
        _ = 0 := by rw [hlin, hsum, zero_smul, sub_zero]
    have h2 : c • (P₃ - P₁) = (-b) • (P₂ - P₁) := by
      rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]
      exact h1
    have h3 : P₃ - P₁ = (-b / c) • (P₂ - P₁) := by
      rw [div_eq_inv_mul, mul_smul, ← h2, inv_smul_smul₀ hc]
    rw [vadd_eq_add, ← h3]
    abel

/-- **Monge's theorem (external centers)**: for three circles with centers `O₁, O₂, O₃` and
distinct positive radii `r₁, r₂, r₃`, the three external homothetic centers `H₁₂, H₂₃, H₃₁`
are collinear. -/
public theorem monges_theorem_external (O₁ O₂ O₃ : EuclideanSpace ℝ (Fin 2))
    {r₁ r₂ r₃ : ℝ} (h₁₂ : r₁ ≠ r₂) (h₂₃ : r₂ ≠ r₃) (h₃₁ : r₃ ≠ r₁) (hr₂ : r₂ ≠ 0) :
    Collinear ℝ ({extCenter O₁ r₁ O₂ r₂, extCenter O₂ r₂ O₃ r₃, extCenter O₃ r₃ O₁ r₁} :
      Set (EuclideanSpace ℝ (Fin 2))) := by
  have h21 : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  have h32 : r₃ - r₂ ≠ 0 := sub_ne_zero.mpr h₂₃.symm
  have h13 : r₁ - r₃ ≠ 0 := sub_ne_zero.mpr h₃₁.symm
  refine collinear_of_linear_comb (a := r₃ * (r₂ - r₁)) (b := r₁ * (r₃ - r₂))
    (c := r₂ * (r₁ - r₃)) (mul_ne_zero hr₂ h13) (by ring) ?_
  dsimp [extCenter]
  rw [mul_smul, smul_inv_smul₀ h21, mul_smul, smul_inv_smul₀ h32, mul_smul, smul_inv_smul₀ h13]
  module

/-- **Monge's theorem (mixed internal and external centers)**: for three circles with centers
`O₁, O₂, O₃` and positive radii `r₁, r₂, r₃` with `r₁ ≠ r₃`, the two internal homothetic centers
`I₁₂, I₂₃` and the external homothetic center `H₃₁` are collinear. -/
public theorem monges_theorem_internal_external (O₁ O₂ O₃ : EuclideanSpace ℝ (Fin 2))
    {r₁ r₂ r₃ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (h₃₁ : r₃ ≠ r₁) :
    Collinear ℝ ({intCenter O₁ r₁ O₂ r₂, intCenter O₂ r₂ O₃ r₃, extCenter O₃ r₃ O₁ r₁} :
      Set (EuclideanSpace ℝ (Fin 2))) := by
  have h21 : r₂ + r₁ ≠ 0 := (add_pos hr₂ hr₁).ne'
  have h32 : r₃ + r₂ ≠ 0 := (add_pos hr₃ hr₂).ne'
  have h13 : r₁ - r₃ ≠ 0 := sub_ne_zero.mpr h₃₁.symm
  refine collinear_of_linear_comb (a := r₃ * (r₂ + r₁)) (b := -(r₁ * (r₃ + r₂)))
    (c := r₂ * (r₁ - r₃)) (mul_ne_zero hr₂.ne' h13) (by ring) ?_
  dsimp [intCenter, extCenter]
  rw [mul_smul, smul_inv_smul₀ h21, neg_smul, mul_smul, smul_inv_smul₀ h32,
    mul_smul, smul_inv_smul₀ h13]
  module

end

end MongesTheorem
