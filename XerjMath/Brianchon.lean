module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Brianchon's theorem (and Pascal's theorem by projective duality)

This file proves **Brianchon's theorem** (`Q119450` in the Xerj Math observatory) in `ℙ²(K)` over
an arbitrary field `K` with `2 ≠ (0 : K)`:

* `Brianchon.pascal_standard_conic`: Pascal's theorem for six points on the standard conic
  `x * z = y ^ 2`.
* `Brianchon.pascal_conic`: Pascal's theorem for six points on any nondegenerate symmetric conic
  `dotProduct P (M.mulVec P) = 0` (`Mᵀ = M`, `M.det ≠ 0`).
* `Brianchon.brianchon_tangent_lines`: Brianchon's theorem for six tangent lines `ℓᵢ = M.mulVec Pᵢ`
  at points `Pᵢ` on any nondegenerate symmetric conic `M`: the three main diagonals `V₁ × V₄`,
  `V₂ × V₅`, `V₃ × V₆` of the circumscribed hexagon are concurrent
  (`(Matrix.of ![D₁, D₂, D₃]).det = 0`).
* `Brianchon.brianchon_dual_conic`: Brianchon's theorem for any six lines `ℓ₁, ..., ℓ₆` satisfying
  the dual conic equation `dotProduct ℓᵢ (M⁻¹.mulVec ℓᵢ) = 0`.
* `Brianchon.brianchon_standard_conic`: specialization to the standard dual conic
  `4 * ℓ 0 * ℓ 2 = (ℓ 1) ^ 2`.
-/

open Matrix

namespace Brianchon

section Private

private lemma det_fin3 {K : Type*} [CommRing K] (A : Matrix (Fin 3) (Fin 3) K) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
      A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
      A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0) := by
  rw [Matrix.det_fin_three]
  ring

private lemma det_of_rows_eq_triple {K : Type*} [CommRing K] (u v w : Fin 3 → K) :
    (Matrix.of ![u, v, w]).det = dotProduct (crossProduct u v) w := by
  rw [det_fin3]
  simp only [crossProduct, LinearMap.mk₂_apply, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

private lemma cross_cross_eq_sub {K : Type*} [CommRing K] (a b c d : Fin 3 → K) :
    crossProduct (crossProduct a b) (crossProduct c d) =
      (Matrix.of ![a, b, d]).det • c - (Matrix.of ![a, b, c]).det • d := by
  rw [det_of_rows_eq_triple, det_of_rows_eq_triple]
  ext i
  fin_cases i <;>
    simp [crossProduct, dotProduct, Fin.sum_univ_three] <;>
    ring

private lemma det_of_mulVec_rows {K : Type*} [CommRing K]
    (A : Matrix (Fin 3) (Fin 3) K) (w₁ w₂ w₃ : Fin 3 → K) :
    (Matrix.of ![A.mulVec w₁, A.mulVec w₂, A.mulVec w₃]).det =
      A.det * (Matrix.of ![w₁, w₂, w₃]).det := by
  have hmul :
      Matrix.of ![A.mulVec w₁, A.mulVec w₂, A.mulVec w₃] = Matrix.of ![w₁, w₂, w₃] * Aᵀ := by
    ext i j
    fin_cases i <;>
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  rw [hmul, Matrix.det_mul, Matrix.det_transpose, mul_comm]

private lemma cross_mulVec_cross_mulVec {K : Type*} [CommRing K]
    (A : Matrix (Fin 3) (Fin 3) K) (u₁ u₂ v₁ v₂ : Fin 3 → K) :
    crossProduct (crossProduct (A.mulVec u₁) (A.mulVec u₂))
      (crossProduct (A.mulVec v₁) (A.mulVec v₂)) =
      A.det • A.mulVec (crossProduct (crossProduct u₁ u₂) (crossProduct v₁ v₂)) := by
  rw [cross_cross_eq_sub, cross_cross_eq_sub, det_of_mulVec_rows, det_of_mulVec_rows,
    Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_sub, smul_smul, smul_smul]

private lemma det_of_smul_rows {K : Type*} [CommRing K]
    (a b c : K) (u v w : Fin 3 → K) :
    (Matrix.of ![a • u, b • v, c • w]).det = a * b * c * (Matrix.of ![u, v, w]).det := by
  rw [det_fin3, det_fin3]
  simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

private lemma det_pascal_affine {K : Type*} [CommRing K] (u₁ u₂ u₃ u₄ u₅ u₆ : K) :
    let L₁₂ : Fin 3 → K := ![u₁ * u₂, -(u₁ + u₂), 1]
    let L₂₃ : Fin 3 → K := ![u₂ * u₃, -(u₂ + u₃), 1]
    let L₃₄ : Fin 3 → K := ![u₃ * u₄, -(u₃ + u₄), 1]
    let L₄₅ : Fin 3 → K := ![u₄ * u₅, -(u₄ + u₅), 1]
    let L₅₆ : Fin 3 → K := ![u₅ * u₆, -(u₅ + u₆), 1]
    let L₆₁ : Fin 3 → K := ![u₆ * u₁, -(u₆ + u₁), 1]
    (Matrix.of ![crossProduct L₁₂ L₄₅, crossProduct L₂₃ L₅₆, crossProduct L₃₄ L₆₁]).det = 0 := by
  intro L₁₂ L₂₃ L₃₄ L₄₅ L₅₆ L₆₁
  rw [det_fin3]
  simp only [L₁₂, L₂₃, L₃₄, L₄₅, L₅₆, L₆₁, crossProduct, LinearMap.mk₂_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

private lemma det_pascal_s1_zero_unit {K : Type*} [CommRing K]
    (s₂ t₂ s₃ t₃ s₄ t₄ s₅ t₅ s₆ t₆ : K) :
    let L₁₂ : Fin 3 → K := ![t₂, -s₂, 0]
    let L₂₃ : Fin 3 → K := ![t₂ * t₃, -(s₂ * t₃ + s₃ * t₂), s₂ * s₃]
    let L₃₄ : Fin 3 → K := ![t₃ * t₄, -(s₃ * t₄ + s₄ * t₃), s₃ * s₄]
    let L₄₅ : Fin 3 → K := ![t₄ * t₅, -(s₄ * t₅ + s₅ * t₄), s₄ * s₅]
    let L₅₆ : Fin 3 → K := ![t₅ * t₆, -(s₅ * t₆ + s₆ * t₅), s₅ * s₆]
    let L₆₁ : Fin 3 → K := ![t₆, -s₆, 0]
    (Matrix.of ![crossProduct L₁₂ L₄₅, crossProduct L₂₃ L₅₆, crossProduct L₃₄ L₆₁]).det = 0 := by
  intro L₁₂ L₂₃ L₃₄ L₄₅ L₅₆ L₆₁
  rw [det_fin3]
  simp only [L₁₂, L₂₃, L₃₄, L₄₅, L₅₆, L₆₁, crossProduct, LinearMap.mk₂_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

private lemma det_pascal_s1_zero {K : Type*} [CommRing K]
    (t₁ s₂ t₂ s₃ t₃ s₄ t₄ s₅ t₅ s₆ t₆ : K) :
    let L₁₂ : Fin 3 → K := ![t₁ * t₂, -(0 * t₂ + s₂ * t₁), 0 * s₂]
    let L₂₃ : Fin 3 → K := ![t₂ * t₃, -(s₂ * t₃ + s₃ * t₂), s₂ * s₃]
    let L₃₄ : Fin 3 → K := ![t₃ * t₄, -(s₃ * t₄ + s₄ * t₃), s₃ * s₄]
    let L₄₅ : Fin 3 → K := ![t₄ * t₅, -(s₄ * t₅ + s₅ * t₄), s₄ * s₅]
    let L₅₆ : Fin 3 → K := ![t₅ * t₆, -(s₅ * t₆ + s₆ * t₅), s₅ * s₆]
    let L₆₁ : Fin 3 → K := ![t₆ * t₁, -(s₆ * t₁ + 0 * t₆), s₆ * 0]
    (Matrix.of ![crossProduct L₁₂ L₄₅, crossProduct L₂₃ L₅₆, crossProduct L₃₄ L₆₁]).det = 0 := by
  intro L₁₂ L₂₃ L₃₄ L₄₅ L₅₆ L₆₁
  have h12 : L₁₂ = t₁ • ![t₂, -s₂, 0] := by
    ext i
    fin_cases i
    · simp [L₁₂]
    · simp [L₁₂]; ring
    · simp [L₁₂]
  have h61 : L₆₁ = t₁ • ![t₆, -s₆, 0] := by
    ext i
    fin_cases i
    · simp [L₆₁, mul_comm]
    · simp [L₆₁]; ring
    · simp [L₆₁]
  rw [h12, h61]
  simp only [map_smul, LinearMap.smul_apply]
  have h := det_of_smul_rows t₁ (1 : K) t₁
    (crossProduct ![t₂, -s₂, 0] L₄₅) (crossProduct L₂₃ L₅₆) (crossProduct L₃₄ ![t₆, -s₆, 0])
  simp only [one_smul] at h
  rw [h, det_pascal_s1_zero_unit, mul_zero]

private lemma det_pascal_cycle {K : Type*} [CommRing K] (w₁ w₂ w₃ : Fin 3 → K) :
    (Matrix.of ![w₁, w₂, w₃]).det = (Matrix.of ![w₂, w₃, w₁]).det := by
  rw [det_fin3, det_fin3]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma cross_neg_swap {K : Type*} [CommRing K] (u v : Fin 3 → K) :
    crossProduct u v = (-1 : K) • crossProduct v u := by
  ext i
  fin_cases i <;> simp [crossProduct] <;> ring

private lemma det_pascal_shift_eq_zero {K : Type*} [CommRing K]
    (L₁₂ L₂₃ L₃₄ L₄₅ L₅₆ L₆₁ : Fin 3 → K)
    (h : (Matrix.of ![crossProduct L₂₃ L₅₆, crossProduct L₃₄ L₆₁, crossProduct L₄₅ L₁₂]).det = 0) :
    (Matrix.of ![crossProduct L₁₂ L₄₅, crossProduct L₂₃ L₅₆, crossProduct L₃₄ L₆₁]).det = 0 := by
  have hswap : crossProduct L₁₂ L₄₅ = (-1 : K) • crossProduct L₄₅ L₁₂ := cross_neg_swap L₁₂ L₄₅
  rw [det_pascal_cycle, hswap]
  have h1 : (Matrix.of ![crossProduct L₂₃ L₅₆, crossProduct L₃₄ L₆₁,
      (-1 : K) • crossProduct L₄₅ L₁₂]).det =
      1 * 1 * (-1 : K) *
        (Matrix.of ![crossProduct L₂₃ L₅₆, crossProduct L₃₄ L₆₁, crossProduct L₄₅ L₁₂]).det := by
    have := det_of_smul_rows (1 : K) 1 (-1 : K) (crossProduct L₂₃ L₅₆) (crossProduct L₃₄ L₆₁)
      (crossProduct L₄₅ L₁₂)
    simpa only [one_smul] using this
  rw [h1, h, mul_zero]

private lemma det_pascal_param {K : Type*} [Field K]
    (s₁ t₁ s₂ t₂ s₃ t₃ s₄ t₄ s₅ t₅ s₆ t₆ : K) :
    let L₁₂ : Fin 3 → K := ![t₁ * t₂, -(s₁ * t₂ + s₂ * t₁), s₁ * s₂]
    let L₂₃ : Fin 3 → K := ![t₂ * t₃, -(s₂ * t₃ + s₃ * t₂), s₂ * s₃]
    let L₃₄ : Fin 3 → K := ![t₃ * t₄, -(s₃ * t₄ + s₄ * t₃), s₃ * s₄]
    let L₄₅ : Fin 3 → K := ![t₄ * t₅, -(s₄ * t₅ + s₅ * t₄), s₄ * s₅]
    let L₅₆ : Fin 3 → K := ![t₅ * t₆, -(s₅ * t₆ + s₆ * t₅), s₅ * s₆]
    let L₆₁ : Fin 3 → K := ![t₆ * t₁, -(s₆ * t₁ + s₁ * t₆), s₆ * s₁]
    (Matrix.of ![crossProduct L₁₂ L₄₅, crossProduct L₂₃ L₅₆, crossProduct L₃₄ L₆₁]).det = 0 := by
  intro L₁₂ L₂₃ L₃₄ L₄₅ L₅₆ L₆₁
  by_cases hs₁ : s₁ = 0
  · subst hs₁; exact det_pascal_s1_zero t₁ s₂ t₂ s₃ t₃ s₄ t₄ s₅ t₅ s₆ t₆
  by_cases hs₂ : s₂ = 0
  · subst hs₂
    apply det_pascal_shift_eq_zero
    exact det_pascal_s1_zero t₂ s₃ t₃ s₄ t₄ s₅ t₅ s₆ t₆ s₁ t₁
  by_cases hs₃ : s₃ = 0
  · subst hs₃
    apply det_pascal_shift_eq_zero; apply det_pascal_shift_eq_zero
    exact det_pascal_s1_zero t₃ s₄ t₄ s₅ t₅ s₆ t₆ s₁ t₁ s₂ t₂
  by_cases hs₄ : s₄ = 0
  · subst hs₄
    apply det_pascal_shift_eq_zero; apply det_pascal_shift_eq_zero; apply det_pascal_shift_eq_zero
    exact det_pascal_s1_zero t₄ s₅ t₅ s₆ t₆ s₁ t₁ s₂ t₂ s₃ t₃
  by_cases hs₅ : s₅ = 0
  · subst hs₅
    apply det_pascal_shift_eq_zero; apply det_pascal_shift_eq_zero
    apply det_pascal_shift_eq_zero; apply det_pascal_shift_eq_zero
    exact det_pascal_s1_zero t₅ s₆ t₆ s₁ t₁ s₂ t₂ s₃ t₃ s₄ t₄
  by_cases hs₆ : s₆ = 0
  · subst hs₆
    apply det_pascal_shift_eq_zero; apply det_pascal_shift_eq_zero
    apply det_pascal_shift_eq_zero; apply det_pascal_shift_eq_zero
    apply det_pascal_shift_eq_zero
    exact det_pascal_s1_zero t₆ s₁ t₁ s₂ t₂ s₃ t₃ s₄ t₄ s₅ t₅
  have hL : ∀ {a b c d : K}, a ≠ 0 → c ≠ 0 →
      ![b * d, -(a * d + c * b), a * c] = (a * c) • ![(b / a) * (d / c), -(b / a + d / c), 1] := by
    intro a b c d ha hc
    ext i
    fin_cases i
    · simp; field_simp [ha, hc]
    · simp; field_simp [ha, hc]; ring
    · simp
  dsimp only [L₁₂, L₂₃, L₃₄, L₄₅, L₅₆, L₆₁]
  rw [hL hs₁ hs₂, hL hs₂ hs₃, hL hs₃ hs₄, hL hs₄ hs₅, hL hs₅ hs₆, hL hs₆ hs₁]
  simp only [map_smul, LinearMap.smul_apply, smul_smul]
  rw [det_of_smul_rows, det_pascal_affine, mul_zero]

private lemma param_standard_conic {K : Type*} [Field K] {P : Fin 3 → K}
    (hP : P 0 * P 2 = P 1 ^ 2) :
    ∃ (c s t : K), P = c • ![s ^ 2, s * t, t ^ 2] := by
  by_cases h0 : P 0 = 0
  · have h1 : P 1 = 0 := by
      have : P 1 ^ 2 = 0 := by rw [← hP, h0, zero_mul]
      exact sq_eq_zero_iff.mp this
    refine ⟨P 2, 0, 1, ?_⟩
    ext i
    fin_cases i <;> simp [h0, h1]
  · refine ⟨(P 0)⁻¹, P 0, P 1, ?_⟩
    ext i
    fin_cases i
    · simp [sq, inv_mul_cancel_left₀ h0]
    · simp [inv_mul_cancel_left₀ h0]
    · simp [← hP, inv_mul_cancel_left₀ h0]

private lemma cross_param_standard_conic {K : Type*} [CommRing K] (s₁ t₁ s₂ t₂ : K) :
    crossProduct ![s₁ ^ 2, s₁ * t₁, t₁ ^ 2] ![s₂ ^ 2, s₂ * t₂, t₂ ^ 2] =
      (s₁ * t₂ - s₂ * t₁) • ![t₁ * t₂, -(s₁ * t₂ + s₂ * t₁), s₁ * s₂] := by
  ext i
  fin_cases i <;> simp [crossProduct] <;> ring

private lemma det_pascal_of_all_dep {K : Type*} [Field K]
    (P₁ P₂ P₃ P₄ P₅ P₆ : Fin 3 → K)
    (hdep : ∀ i j k : Fin 6,
      (Matrix.of ![ ![P₁, P₂, P₃, P₄, P₅, P₆] i,
                    ![P₁, P₂, P₃, P₄, P₅, P₆] j,
                    ![P₁, P₂, P₃, P₄, P₅, P₆] k ]).det = 0) :
    (Matrix.of
      ![crossProduct (crossProduct P₁ P₂) (crossProduct P₄ P₅),
        crossProduct (crossProduct P₂ P₃) (crossProduct P₅ P₆),
        crossProduct (crossProduct P₃ P₄) (crossProduct P₆ P₁)]).det = 0 := by
  have h0_124 : (Matrix.of ![P₁, P₂, P₄]).det = 0 := hdep 0 1 3
  have h0_125 : (Matrix.of ![P₁, P₂, P₅]).det = 0 := hdep 0 1 4
  have hW1 : crossProduct (crossProduct P₁ P₂) (crossProduct P₄ P₅) = 0 := by
    rw [cross_cross_eq_sub, h0_125, h0_124, zero_smul, zero_smul, sub_zero]
  rw [hW1, det_fin3]
  simp

private lemma det_pascal_of_linear_transform {K : Type*} [CommRing K]
    (G : Matrix (Fin 3) (Fin 3) K) (Q₁ Q₂ Q₃ Q₄ Q₅ Q₆ : Fin 3 → K) :
    (Matrix.of
      ![crossProduct (crossProduct (G.mulVec Q₁) (G.mulVec Q₂))
          (crossProduct (G.mulVec Q₄) (G.mulVec Q₅)),
        crossProduct (crossProduct (G.mulVec Q₂) (G.mulVec Q₃))
          (crossProduct (G.mulVec Q₅) (G.mulVec Q₆)),
        crossProduct (crossProduct (G.mulVec Q₃) (G.mulVec Q₄))
          (crossProduct (G.mulVec Q₆) (G.mulVec Q₁))]).det =
      G.det ^ 4 *
        (Matrix.of
          ![crossProduct (crossProduct Q₁ Q₂) (crossProduct Q₄ Q₅),
            crossProduct (crossProduct Q₂ Q₃) (crossProduct Q₅ Q₆),
            crossProduct (crossProduct Q₃ Q₄) (crossProduct Q₆ Q₁)]).det := by
  rw [cross_mulVec_cross_mulVec, cross_mulVec_cross_mulVec, cross_mulVec_cross_mulVec,
    det_of_smul_rows, det_of_mulVec_rows]
  ring

end Private

public section

/-- **Pascal's theorem** on the standard conic `x * z = y ^ 2` in `ℙ²(K)` over any field `K`. -/
theorem pascal_standard_conic {K : Type*} [Field K]
    {P₁ P₂ P₃ P₄ P₅ P₆ : Fin 3 → K}
    (h₁ : P₁ 0 * P₁ 2 = P₁ 1 ^ 2) (h₂ : P₂ 0 * P₂ 2 = P₂ 1 ^ 2)
    (h₃ : P₃ 0 * P₃ 2 = P₃ 1 ^ 2) (h₄ : P₄ 0 * P₄ 2 = P₄ 1 ^ 2)
    (h₅ : P₅ 0 * P₅ 2 = P₅ 1 ^ 2) (h₆ : P₆ 0 * P₆ 2 = P₆ 1 ^ 2) :
    (Matrix.of
      ![crossProduct (crossProduct P₁ P₂) (crossProduct P₄ P₅),
        crossProduct (crossProduct P₂ P₃) (crossProduct P₅ P₆),
        crossProduct (crossProduct P₃ P₄) (crossProduct P₆ P₁)]).det = 0 := by
  obtain ⟨c₁, s₁, t₁, rfl⟩ := param_standard_conic h₁
  obtain ⟨c₂, s₂, t₂, rfl⟩ := param_standard_conic h₂
  obtain ⟨c₃, s₃, t₃, rfl⟩ := param_standard_conic h₃
  obtain ⟨c₄, s₄, t₄, rfl⟩ := param_standard_conic h₄
  obtain ⟨c₅, s₅, t₅, rfl⟩ := param_standard_conic h₅
  obtain ⟨c₆, s₆, t₆, rfl⟩ := param_standard_conic h₆
  simp only [map_smul, LinearMap.smul_apply, cross_param_standard_conic, smul_smul]
  rw [det_of_smul_rows, det_pascal_param, mul_zero]

/-- **Pascal's theorem** for any nondegenerate symmetric conic `M` in `ℙ²(K)` over a field `K`:
for any six points `P₁, ..., P₆` on `dotProduct P (M.mulVec P) = 0`, the three opposite-side
intersections `(P₁ × P₂) × (P₄ × P₅)`, `(P₂ × P₃) × (P₅ × P₆)`, `(P₃ × P₄) × (P₆ × P₁)` are
collinear (`det = 0`). -/
theorem pascal_conic {K : Type*} [Field K]
    {M : Matrix (Fin 3) (Fin 3) K} (hMsym : M.IsSymm) (hMdet : M.det ≠ 0)
    {P₁ P₂ P₃ P₄ P₅ P₆ : Fin 3 → K}
    (h₁ : dotProduct P₁ (M.mulVec P₁) = 0) (h₂ : dotProduct P₂ (M.mulVec P₂) = 0)
    (h₃ : dotProduct P₃ (M.mulVec P₃) = 0) (h₄ : dotProduct P₄ (M.mulVec P₄) = 0)
    (h₅ : dotProduct P₅ (M.mulVec P₅) = 0) (h₆ : dotProduct P₆ (M.mulVec P₆) = 0) :
    (Matrix.of
      ![crossProduct (crossProduct P₁ P₂) (crossProduct P₄ P₅),
        crossProduct (crossProduct P₂ P₃) (crossProduct P₅ P₆),
        crossProduct (crossProduct P₃ P₄) (crossProduct P₆ P₁)]).det = 0 := by
  let Ps : Fin 6 → Fin 3 → K := ![P₁, P₂, P₃, P₄, P₅, P₆]
  have hPs : ∀ i : Fin 6, dotProduct (Ps i) (M.mulVec (Ps i)) = 0 := by
    intro i; fin_cases i <;> assumption
  by_cases hdep : ∀ i j k : Fin 6, (Matrix.of ![Ps i, Ps j, Ps k]).det = 0
  · exact det_pascal_of_all_dep P₁ P₂ P₃ P₄ P₅ P₆ hdep
  · push Not at hdep
    obtain ⟨i₀, j₀, k₀, hBdet'⟩ := hdep
    let B : Matrix (Fin 3) (Fin 3) K := (Matrix.of ![Ps i₀, Ps j₀, Ps k₀])ᵀ
    have hBdet : B.det ≠ 0 := by
      show (Matrix.of ![Ps i₀, Ps j₀, Ps k₀])ᵀ.det ≠ 0
      rw [Matrix.det_transpose]
      exact hBdet'
    let M' : Matrix (Fin 3) (Fin 3) K := Bᵀ * M * B
    have hM'sym : M'.IsSymm := by
      dsimp [M']
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hMsym.eq, Matrix.mul_assoc]
    have hM'diag : ∀ r : Fin 3, M' r r = 0 := by
      intro r
      have hquad : M' r r = dotProduct (![Ps i₀, Ps j₀, Ps k₀] r)
          (M.mulVec (![Ps i₀, Ps j₀, Ps k₀] r)) := by
        dsimp [M', B]
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
        ring
      rw [hquad]
      fin_cases r <;> simp [hPs]
    set a : K := M' 1 2
    set b : K := M' 0 2
    set c : K := M' 0 1
    have hM'_eq : M' = Matrix.of ![![0, c, b], ![c, 0, a], ![b, a, 0]] := by
      have h10 : M' 1 0 = c := hM'sym.apply 0 1
      have h20 : M' 2 0 = b := hM'sym.apply 0 2
      have h21 : M' 2 1 = a := hM'sym.apply 1 2
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp [a, b, c, hM'diag 0, hM'diag 1, hM'diag 2, h10, h20, h21]
    have hM'det : M'.det ≠ 0 := by
      dsimp [M']
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero (mul_ne_zero hBdet hMdet) hBdet
    have h2abc : 2 * a * b * c ≠ 0 := by
      have hd : M'.det = 2 * a * b * c := by
        rw [hM'_eq, det_fin3]
        simp
        ring
      rwa [← hd]
    have ha : a ≠ 0 := fun h => h2abc (by rw [h]; ring)
    have hb : b ≠ 0 := fun h => h2abc (by rw [h]; ring)
    have hc : c ≠ 0 := fun h => h2abc (by rw [h]; ring)
    let D : Matrix (Fin 3) (Fin 3) K := Matrix.diagonal ![a, b, c]
    let A : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, -1, 0]]
    let G : Matrix (Fin 3) (Fin 3) K := B * D * A
    have hAdet : A.det = 1 := by
      dsimp [A]; rw [det_fin3]; simp
    have hDdet : D.det = a * b * c := by
      dsimp [D]; rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp [mul_assoc]
    have hGdet : G.det ≠ 0 := by
      dsimp [G]
      rw [Matrix.det_mul, Matrix.det_mul, hDdet, hAdet, mul_one]
      exact mul_ne_zero hBdet (mul_ne_zero (mul_ne_zero ha hb) hc)
    have hGMG : ∀ Q : Fin 3 → K,
        dotProduct (G.mulVec Q) (M.mulVec (G.mulVec Q)) =
          2 * a * b * c * (Q 0 * Q 2 - Q 1 ^ 2) := by
      intro Q
      set v : Fin 3 → K := (D * A).mulVec Q
      have h1 : dotProduct (G.mulVec Q) (M.mulVec (G.mulVec Q)) =
          dotProduct v (M'.mulVec v) := by
        dsimp [v, G, M']
        rw [Matrix.mul_assoc B D A, ← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_three]
        ring
      have hv0 : v 0 = a * (Q 0 + Q 1) := by
        dsimp [v, D, A]
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hv1 : v 1 = b * (Q 1 + Q 2) := by
        dsimp [v, D, A]
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hv2 : v 2 = -c * Q 1 := by
        dsimp [v, D, A]
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [h1, hM'_eq]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      rw [hv0, hv1, hv2]
      ring
    have hGinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hGdet)
    have hQ : ∀ P : Fin 3 → K, dotProduct P (M.mulVec P) = 0 →
        let Q := G⁻¹.mulVec P
        G.mulVec Q = P ∧ Q 0 * Q 2 = Q 1 ^ 2 := by
      intro P hP
      have hGP : G.mulVec (G⁻¹.mulVec P) = P := by
        rw [Matrix.mulVec_mulVec, hGinv, Matrix.one_mulVec]
      refine ⟨hGP, ?_⟩
      have h0 : 2 * a * b * c * (G⁻¹.mulVec P 0 * G⁻¹.mulVec P 2 - G⁻¹.mulVec P 1 ^ 2) = 0 := by
        rw [← hGMG (G⁻¹.mulVec P), hGP, hP]
      have hsub := (mul_eq_zero.mp h0).resolve_left h2abc
      linear_combination hsub
    obtain ⟨hGP₁, hQ₁⟩ := hQ P₁ h₁
    obtain ⟨hGP₂, hQ₂⟩ := hQ P₂ h₂
    obtain ⟨hGP₃, hQ₃⟩ := hQ P₃ h₃
    obtain ⟨hGP₄, hQ₄⟩ := hQ P₄ h₄
    obtain ⟨hGP₅, hQ₅⟩ := hQ P₅ h₅
    obtain ⟨hGP₆, hQ₆⟩ := hQ P₆ h₆
    rw [← hGP₁, ← hGP₂, ← hGP₃, ← hGP₄, ← hGP₅, ← hGP₆, det_pascal_of_linear_transform,
      pascal_standard_conic hQ₁ hQ₂ hQ₃ hQ₄ hQ₅ hQ₆, mul_zero]

/-- **Brianchon's theorem** (tangent lines to a nondegenerate symmetric conic): given a symmetric
invertible `3 × 3` matrix `M` over a field `K` and six tangent lines `ℓᵢ = M.mulVec Pᵢ`
at points `Pᵢ` on the conic `dotProduct Pᵢ (M.mulVec Pᵢ) = 0`, the three main diagonals of the
circumscribed hexagon `V₁ = ℓ₁ × ℓ₂`, ..., `V₆ = ℓ₆ × ℓ₁` are concurrent:
`(Matrix.of ![V₁ × V₄, V₂ × V₅, V₃ × V₆]).det = 0`. -/
theorem brianchon_tangent_lines {K : Type*} [Field K]
    {M : Matrix (Fin 3) (Fin 3) K} (hMsym : M.IsSymm) (hMdet : M.det ≠ 0)
    {P₁ P₂ P₃ P₄ P₅ P₆ : Fin 3 → K}
    (h₁ : dotProduct P₁ (M.mulVec P₁) = 0) (h₂ : dotProduct P₂ (M.mulVec P₂) = 0)
    (h₃ : dotProduct P₃ (M.mulVec P₃) = 0) (h₄ : dotProduct P₄ (M.mulVec P₄) = 0)
    (h₅ : dotProduct P₅ (M.mulVec P₅) = 0) (h₆ : dotProduct P₆ (M.mulVec P₆) = 0) :
    let ℓ₁ := M.mulVec P₁; let ℓ₂ := M.mulVec P₂; let ℓ₃ := M.mulVec P₃
    let ℓ₄ := M.mulVec P₄; let ℓ₅ := M.mulVec P₅; let ℓ₆ := M.mulVec P₆
    let V₁ := crossProduct ℓ₁ ℓ₂; let V₂ := crossProduct ℓ₂ ℓ₃; let V₃ := crossProduct ℓ₃ ℓ₄
    let V₄ := crossProduct ℓ₄ ℓ₅; let V₅ := crossProduct ℓ₅ ℓ₆; let V₆ := crossProduct ℓ₆ ℓ₁
    (Matrix.of ![crossProduct V₁ V₄, crossProduct V₂ V₅, crossProduct V₃ V₆]).det = 0 := by
  dsimp only
  rw [det_pascal_of_linear_transform, pascal_conic hMsym hMdet h₁ h₂ h₃ h₄ h₅ h₆, mul_zero]

/-- **Brianchon's theorem** (dual conic form): given a symmetric invertible `3 × 3` matrix `M`
over a field `K` and six lines `ℓ₁, ..., ℓ₆` satisfying the dual conic equation
`dotProduct ℓᵢ (M⁻¹.mulVec ℓᵢ) = 0`, the three main diagonals of the circumscribed hexagon
`V₁ = ℓ₁ × ℓ₂`, ..., `V₆ = ℓ₆ × ℓ₁` are concurrent:
`(Matrix.of ![V₁ × V₄, V₂ × V₅, V₃ × V₆]).det = 0`. -/
theorem brianchon_dual_conic {K : Type*} [Field K]
    {M : Matrix (Fin 3) (Fin 3) K} (hMsym : M.IsSymm) (hMdet : M.det ≠ 0)
    {ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ : Fin 3 → K}
    (h₁ : dotProduct ℓ₁ (M⁻¹.mulVec ℓ₁) = 0) (h₂ : dotProduct ℓ₂ (M⁻¹.mulVec ℓ₂) = 0)
    (h₃ : dotProduct ℓ₃ (M⁻¹.mulVec ℓ₃) = 0) (h₄ : dotProduct ℓ₄ (M⁻¹.mulVec ℓ₄) = 0)
    (h₅ : dotProduct ℓ₅ (M⁻¹.mulVec ℓ₅) = 0) (h₆ : dotProduct ℓ₆ (M⁻¹.mulVec ℓ₆) = 0) :
    let V₁ := crossProduct ℓ₁ ℓ₂; let V₂ := crossProduct ℓ₂ ℓ₃; let V₃ := crossProduct ℓ₃ ℓ₄
    let V₄ := crossProduct ℓ₄ ℓ₅; let V₅ := crossProduct ℓ₅ ℓ₆; let V₆ := crossProduct ℓ₆ ℓ₁
    (Matrix.of ![crossProduct V₁ V₄, crossProduct V₂ V₅, crossProduct V₃ V₆]).det = 0 := by
  have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hMdet)
  have hP : ∀ ℓ : Fin 3 → K, dotProduct ℓ (M⁻¹.mulVec ℓ) = 0 →
      M.mulVec (M⁻¹.mulVec ℓ) = ℓ ∧ dotProduct (M⁻¹.mulVec ℓ) (M.mulVec (M⁻¹.mulVec ℓ)) = 0 := by
    intro ℓ hℓ
    have hMℓ : M.mulVec (M⁻¹.mulVec ℓ) = ℓ := by
      rw [Matrix.mulVec_mulVec, hMinv, Matrix.one_mulVec]
    refine ⟨hMℓ, ?_⟩
    rw [hMℓ, dotProduct_comm, hℓ]
  obtain ⟨hM₁, hP₁⟩ := hP ℓ₁ h₁
  obtain ⟨hM₂, hP₂⟩ := hP ℓ₂ h₂
  obtain ⟨hM₃, hP₃⟩ := hP ℓ₃ h₃
  obtain ⟨hM₄, hP₄⟩ := hP ℓ₄ h₄
  obtain ⟨hM₅, hP₅⟩ := hP ℓ₅ h₅
  obtain ⟨hM₆, hP₆⟩ := hP ℓ₆ h₆
  dsimp only
  rw [← hM₁, ← hM₂, ← hM₃, ← hM₄, ← hM₅, ← hM₆]
  exact brianchon_tangent_lines hMsym hMdet hP₁ hP₂ hP₃ hP₄ hP₅ hP₆

/-- **Brianchon's theorem** on the standard conic `x * z = y ^ 2` (dual conic equation
`4 * ℓ 0 * ℓ 2 = (ℓ 1) ^ 2`): for any six tangent lines `ℓ₁, ..., ℓ₆` to `x * z = y ^ 2`,
the three main diagonals of the circumscribed hexagon are concurrent. -/
theorem brianchon_standard_conic {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ : Fin 3 → K}
    (h₁ : 4 * ℓ₁ 0 * ℓ₁ 2 = ℓ₁ 1 ^ 2) (h₂ : 4 * ℓ₂ 0 * ℓ₂ 2 = ℓ₂ 1 ^ 2)
    (h₃ : 4 * ℓ₃ 0 * ℓ₃ 2 = ℓ₃ 1 ^ 2) (h₄ : 4 * ℓ₄ 0 * ℓ₄ 2 = ℓ₄ 1 ^ 2)
    (h₅ : 4 * ℓ₅ 0 * ℓ₅ 2 = ℓ₅ 1 ^ 2) (h₆ : 4 * ℓ₆ 0 * ℓ₆ 2 = ℓ₆ 1 ^ 2) :
    let V₁ := crossProduct ℓ₁ ℓ₂; let V₂ := crossProduct ℓ₂ ℓ₃; let V₃ := crossProduct ℓ₃ ℓ₄
    let V₄ := crossProduct ℓ₄ ℓ₅; let V₅ := crossProduct ℓ₅ ℓ₆; let V₆ := crossProduct ℓ₆ ℓ₁
    (Matrix.of ![crossProduct V₁ V₄, crossProduct V₂ V₅, crossProduct V₃ V₆]).det = 0 := by
  let S : Matrix (Fin 3) (Fin 3) K := Matrix.diagonal ![(2 : K)⁻¹, 1, (2 : K)⁻¹]
  have hSinv : S * Matrix.diagonal ![(2 : K), 1, 2] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Matrix.diagonal_apply, inv_mul_cancel₀ h2]
  have hℓ : ∀ ℓ : Fin 3 → K, 4 * ℓ 0 * ℓ 2 = ℓ 1 ^ 2 →
      let Q := (Matrix.diagonal ![(2 : K), 1, 2]).mulVec ℓ
      S.mulVec Q = ℓ ∧ Q 0 * Q 2 = Q 1 ^ 2 := by
    intro ℓ h
    refine ⟨?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, hSinv, Matrix.one_mulVec]
    · simp only [Matrix.mulVec_diagonal,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      linear_combination h
  obtain ⟨hS₁, hQ₁⟩ := hℓ ℓ₁ h₁
  obtain ⟨hS₂, hQ₂⟩ := hℓ ℓ₂ h₂
  obtain ⟨hS₃, hQ₃⟩ := hℓ ℓ₃ h₃
  obtain ⟨hS₄, hQ₄⟩ := hℓ ℓ₄ h₄
  obtain ⟨hS₅, hQ₅⟩ := hℓ ℓ₅ h₅
  obtain ⟨hS₆, hQ₆⟩ := hℓ ℓ₆ h₆
  dsimp only
  rw [← hS₁, ← hS₂, ← hS₃, ← hS₄, ← hS₅, ← hS₆, det_pascal_of_linear_transform,
    pascal_standard_conic hQ₁ hQ₂ hQ₃ hQ₄ hQ₅ hQ₆, mul_zero]

end

end Brianchon
